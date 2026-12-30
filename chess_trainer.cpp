// Шахматный тренер: игра с ботом, подсказки, разбор ошибок и анализ партий.
// Сборка: g++ chess_trainer.cpp -o chess_trainer.exe -lraylib -lopengl32 -lgdi32 -lwinmm

#pragma GCC optimize("O2") // Бот должен считать быстро даже в отладочной сборке

#include <raylib.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

// ================================================================
// 1. ПРАВИЛА
// ================================================================

// Фигуры: белые больше нуля, черные меньше нуля
enum { EMPTY = 0, PAWN, KNIGHT, BISHOP, ROOK, QUEEN, KING };

// Клетки: 0 = a8, 7 = h8, 56 = a1, 63 = h1
struct Move {
    int8_t from = 0, to = 0, promo = 0;
    bool operator==(const Move& o) const { return from == o.from && to == o.to && promo == o.promo; }
    bool Valid() const { return from != to; }
};

struct MoveList {
    Move m[256];
    int n = 0;
    void Add(int from, int to, int promo = 0) {
        m[n].from = (int8_t)from; m[n].to = (int8_t)to; m[n].promo = (int8_t)promo; n++;
    }
    const Move* begin() const { return m; }
    const Move* end() const { return m + n; }
};

enum { CASTLE_WK = 1, CASTLE_WQ = 2, CASTLE_BK = 4, CASTLE_BQ = 8 };

struct Position {
    int8_t b[64] = {};
    bool white = true;  // Чей ход
    int castle = 0;     // Права на рокировку
    int ep = -1;        // Клетка для взятия на проходе
    int half = 0;       // Полуходы без взятий и ходов пешек (правило 50 ходов)
    uint64_t key = 0;   // Отпечаток позиции: для повторений и таблицы бота
};

const char* START_FEN = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";

const int KNIGHT_STEPS[8][2] = {{1, 2}, {2, 1}, {2, -1}, {1, -2}, {-1, -2}, {-2, -1}, {-2, 1}, {-1, 2}};
const int DIRS[8][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}, {1, 1}, {1, -1}, {-1, 1}, {-1, -1}};

bool OnBoard(int x, int y) { return x >= 0 && x < 8 && y >= 0 && y < 8; }

struct Zobrist {
    uint64_t piece[13][64], castle[16], ep[8], side;
    Zobrist() {
        uint64_t s = 0x9E3779B97F4A7C15ULL;
        auto next = [&]() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; };
        for (auto& p : piece) for (auto& v : p) v = next();
        for (auto& v : castle) v = next();
        for (auto& v : ep) v = next();
        side = next();
    }
} zob;

uint64_t ComputeKey(const Position& p) {
    uint64_t k = zob.castle[p.castle];
    for (int s = 0; s < 64; s++) if (p.b[s]) k ^= zob.piece[p.b[s] + 6][s];
    if (p.ep >= 0) k ^= zob.ep[p.ep % 8];
    if (!p.white) k ^= zob.side;
    return k;
}

bool Attacked(const Position& p, int sq, bool byWhite) {
    int x = sq % 8, y = sq / 8, c = byWhite ? 1 : -1;
    int py = y + (byWhite ? 1 : -1);
    if (py >= 0 && py < 8) {
        if (x > 0 && p.b[py * 8 + x - 1] == c * PAWN) return true;
        if (x < 7 && p.b[py * 8 + x + 1] == c * PAWN) return true;
    }
    for (auto& s : KNIGHT_STEPS)
        if (OnBoard(x + s[0], y + s[1]) && p.b[(y + s[1]) * 8 + x + s[0]] == c * KNIGHT) return true;
    for (int d = 0; d < 8; d++) {
        int nx = x + DIRS[d][0], ny = y + DIRS[d][1];
        for (int dist = 1; OnBoard(nx, ny); dist++, nx += DIRS[d][0], ny += DIRS[d][1]) {
            int pc = p.b[ny * 8 + nx] * c;
            if (pc == 0) continue;
            if (pc == QUEEN || (pc == ROOK && d < 4) || (pc == BISHOP && d >= 4) || (pc == KING && dist == 1)) return true;
            break;
        }
    }
    return false;
}

int FindKing(const Position& p, bool white) {
    int k = white ? KING : -KING;
    for (int s = 0; s < 64; s++) if (p.b[s] == k) return s;
    return 0;
}

bool InCheck(const Position& p, bool white) { return Attacked(p, FindKing(p, white), !white); }

// Все ходы, включая оставляющие своего короля под шахом. noisy = только взятия и ферзи
void Generate(const Position& p, MoveList& out, bool noisy = false) {
    int c = p.white ? 1 : -1;
    for (int from = 0; from < 64; from++) {
        int type = p.b[from] * c;
        if (type <= 0) continue;
        int x = from % 8, y = from / 8;

        if (type == PAWN) {
            int dir = p.white ? -1 : 1, startRow = p.white ? 6 : 1, ny = y + dir;
            if (ny < 0 || ny > 7) continue;
            auto add = [&](int to) {
                if (ny != 0 && ny != 7) { out.Add(from, to); return; }
                out.Add(from, to, QUEEN);
                if (!noisy) { out.Add(from, to, ROOK); out.Add(from, to, BISHOP); out.Add(from, to, KNIGHT); }
            };
            int fwd = ny * 8 + x;
            if (!p.b[fwd]) {
                if (!noisy || ny == 0 || ny == 7) add(fwd);
                if (!noisy && y == startRow && !p.b[fwd + dir * 8]) out.Add(from, fwd + dir * 8);
            }
            for (int dx = -1; dx <= 1; dx += 2) {
                if (x + dx < 0 || x + dx > 7) continue;
                int to = fwd + dx;
                if (p.b[to] * c < 0 || to == p.ep) add(to);
            }
        } else if (type == KNIGHT) {
            for (auto& s : KNIGHT_STEPS) {
                if (!OnBoard(x + s[0], y + s[1])) continue;
                int t = (y + s[1]) * 8 + x + s[0];
                if (p.b[t] * c < 0 || (!noisy && !p.b[t])) out.Add(from, t);
            }
        } else {
            int d0 = (type == BISHOP) ? 4 : 0, d1 = (type == ROOK) ? 4 : 8;
            for (int d = d0; d < d1; d++) {
                int nx = x + DIRS[d][0], ny = y + DIRS[d][1];
                while (OnBoard(nx, ny)) {
                    int t = ny * 8 + nx;
                    if (p.b[t] * c > 0) break;
                    if (p.b[t]) { out.Add(from, t); break; }
                    if (!noisy) out.Add(from, t);
                    if (type == KING) break;
                    nx += DIRS[d][0]; ny += DIRS[d][1];
                }
            }
            if (type == KING && !noisy) {
                int k = p.white ? CASTLE_WK : CASTLE_BK, q = p.white ? CASTLE_WQ : CASTLE_BQ;
                if ((p.castle & (k | q)) && !Attacked(p, from, !p.white)) {
                    if ((p.castle & k) && !p.b[from + 1] && !p.b[from + 2] &&
                        !Attacked(p, from + 1, !p.white)) out.Add(from, from + 2);
                    if ((p.castle & q) && !p.b[from - 1] && !p.b[from - 2] && !p.b[from - 3] &&
                        !Attacked(p, from - 1, !p.white)) out.Add(from, from - 2);
                }
            }
        }
    }
}

int CastleMask(int sq) {
    switch (sq) {
        case 60: return ~(CASTLE_WK | CASTLE_WQ);
        case 63: return ~CASTLE_WK;
        case 56: return ~CASTLE_WQ;
        case 4:  return ~(CASTLE_BK | CASTLE_BQ);
        case 7:  return ~CASTLE_BK;
        case 0:  return ~CASTLE_BQ;
    }
    return ~0;
}

// Возвращает новую позицию после хода
Position Apply(const Position& old, Move m) {
    Position p = old;
    auto put = [&](int sq, int pc) {
        if (p.b[sq]) p.key ^= zob.piece[p.b[sq] + 6][sq];
        p.b[sq] = (int8_t)pc;
        if (pc) p.key ^= zob.piece[pc + 6][sq];
    };
    int c = p.white ? 1 : -1, pc = p.b[m.from], type = pc * c;

    p.half = (type == PAWN || p.b[m.to]) ? 0 : p.half + 1;
    if (type == PAWN && m.to == p.ep) put(m.to + c * 8, EMPTY);
    put(m.from, EMPTY);
    put(m.to, m.promo ? m.promo * c : pc);
    if (type == KING && abs(m.to - m.from) == 2) {
        bool shortSide = m.to > m.from;
        put(shortSide ? m.to + 1 : m.to - 2, EMPTY);
        put(shortSide ? m.to - 1 : m.to + 1, ROOK * c);
    }

    p.key ^= zob.castle[p.castle];
    p.castle &= CastleMask(m.from) & CastleMask(m.to);
    p.key ^= zob.castle[p.castle];

    if (p.ep >= 0) p.key ^= zob.ep[p.ep % 8];
    p.ep = -1;
    if (type == PAWN && abs(m.to - m.from) == 16) {
        int x = m.to % 8; // Запоминаем, только если рядом есть пешка соперника
        if ((x > 0 && p.b[m.to - 1] == -c * PAWN) || (x < 7 && p.b[m.to + 1] == -c * PAWN)) {
            p.ep = (m.from + m.to) / 2;
            p.key ^= zob.ep[x];
        }
    }
    p.white = !p.white;
    p.key ^= zob.side;
    return p;
}

std::vector<Move> LegalMoves(const Position& p) {
    MoveList list;
    Generate(p, list);
    std::vector<Move> legal;
    for (const Move& m : list) if (!InCheck(Apply(p, m), p.white)) legal.push_back(m);
    return legal;
}

bool InsufficientMaterial(const Position& p) {
    int minors = 0;
    for (int8_t v : p.b) {
        int t = abs(v);
        if (t == PAWN || t == ROOK || t == QUEEN) return false;
        if (t == KNIGHT || t == BISHOP) minors++;
    }
    return minors <= 1;
}

// ================================================================
// 2. ЗАПИСЬ ХОДОВ, FEN И PGN
// ================================================================

const char PIECE_LETTERS[] = " PNBRQK";
std::string SquareName(int s) { return {(char)('a' + s % 8), (char)('8' - s / 8)}; }

std::string ToSan(const Position& p, Move m) {
    int type = abs(p.b[m.from]);
    std::string s;
    if (type == KING && abs(m.to - m.from) == 2) {
        s = m.to > m.from ? "O-O" : "O-O-O";
    } else {
        bool capture = p.b[m.to] != 0 || (type == PAWN && m.to == p.ep);
        if (type == PAWN) {
            if (capture) s += (char)('a' + m.from % 8);
        } else {
            s += PIECE_LETTERS[type];
            bool other = false, sameFile = false, sameRank = false;
            for (const Move& o : LegalMoves(p)) {
                if (o.to != m.to || o.from == m.from || p.b[o.from] != p.b[m.from]) continue;
                other = true;
                sameFile |= o.from % 8 == m.from % 8;
                sameRank |= o.from / 8 == m.from / 8;
            }
            std::string sq = SquareName(m.from);
            if (other && !sameFile) s += sq[0];
            else if (other && !sameRank) s += sq[1];
            else if (other) s += sq;
        }
        if (capture) s += 'x';
        s += SquareName(m.to);
        if (m.promo) { s += '='; s += PIECE_LETTERS[(int)m.promo]; }
    }
    Position next = Apply(p, m);
    if (InCheck(next, next.white)) s += LegalMoves(next).empty() ? '#' : '+';
    return s;
}

bool ParseFen(const std::string& fen, Position& out) {
    std::istringstream in(fen);
    std::string board, turn, castle = "-", ep = "-";
    int half = 0;
    if (!(in >> board >> turn)) return false;
    in >> castle >> ep;
    if (!(in >> half) || half < 0) half = 0;
    if (turn != "w" && turn != "b") return false;

    Position p;
    int x = 0, y = 0, kings[2] = {0, 0};
    for (char ch : board) {
        if (ch == '/') { if (x != 8) return false; x = 0; if (++y > 7) return false; continue; }
        if (ch >= '1' && ch <= '8') { x += ch - '0'; if (x > 8) return false; continue; }
        int type = 0;
        for (int t = PAWN; t <= KING; t++) if (PIECE_LETTERS[t] == toupper((unsigned char)ch)) type = t;
        if (!type || x > 7) return false;
        bool white = isupper((unsigned char)ch) != 0;
        if (type == PAWN && (y == 0 || y == 7)) return false;
        if (type == KING) kings[white]++;
        p.b[y * 8 + x++] = (int8_t)(white ? type : -type);
    }
    if (y != 7 || x != 8 || kings[0] != 1 || kings[1] != 1) return false;

    p.white = turn == "w";
    p.half = half;
    if (p.b[60] == KING) {
        if (castle.find('K') != std::string::npos && p.b[63] == ROOK) p.castle |= CASTLE_WK;
        if (castle.find('Q') != std::string::npos && p.b[56] == ROOK) p.castle |= CASTLE_WQ;
    }
    if (p.b[4] == -KING) {
        if (castle.find('k') != std::string::npos && p.b[7] == -ROOK) p.castle |= CASTLE_BK;
        if (castle.find('q') != std::string::npos && p.b[0] == -ROOK) p.castle |= CASTLE_BQ;
    }
    if (ep.size() == 2 && ep[0] >= 'a' && ep[0] <= 'h' && ep[1] == (p.white ? '6' : '3')) {
        int s = ('8' - ep[1]) * 8 + ep[0] - 'a', ex = s % 8, c = p.white ? 1 : -1;
        int pawn = s + c * 8;
        if (!p.b[s] && p.b[pawn] == -c * PAWN &&
            ((ex > 0 && p.b[pawn - 1] == c * PAWN) || (ex < 7 && p.b[pawn + 1] == c * PAWN))) p.ep = s;
    }
    if (InCheck(p, !p.white)) return false;
    p.key = ComputeKey(p);
    out = p;
    return true;
}

std::string ToFen(const Position& p) {
    std::string s;
    for (int y = 0; y < 8; y++) {
        int gap = 0;
        for (int x = 0; x < 8; x++) {
            int v = p.b[y * 8 + x];
            if (!v) { gap++; continue; }
            if (gap) { s += (char)('0' + gap); gap = 0; }
            char ch = PIECE_LETTERS[abs(v)];
            s += v > 0 ? ch : (char)tolower(ch);
        }
        if (gap) s += (char)('0' + gap);
        if (y < 7) s += '/';
    }
    s += p.white ? " w " : " b ";
    if (!p.castle) s += '-';
    if (p.castle & CASTLE_WK) s += 'K';
    if (p.castle & CASTLE_WQ) s += 'Q';
    if (p.castle & CASTLE_BK) s += 'k';
    if (p.castle & CASTLE_BQ) s += 'q';
    s += " " + (p.ep >= 0 ? SquareName(p.ep) : std::string("-"));
    return s + " " + std::to_string(p.half) + " 1";
}

// Убирает из записи хода всё лишнее: Nf3+!? -> Nf3, 0-0 -> O-O
std::string CleanSan(const std::string& s) {
    std::string r;
    for (char c : s) {
        if (strchr("+#!?=", c)) continue;
        r += c == '0' ? 'O' : c;
    }
    return r;
}

// Разбирает PGN или FEN. При ошибке возвращает false и текст ошибки
bool ParseGame(const std::string& text, Position& start, std::vector<Move>& moves, std::string& error) {
    moves.clear();
    ParseFen(START_FEN, start);
    if (ParseFen(text, start)) return true;

    std::string body;
    int depth = 0;
    bool brace = false, lineComment = false;
    for (size_t i = 0; i < text.size(); i++) {
        char ch = text[i];
        if (lineComment) { if (ch == '\n') lineComment = false; continue; }
        if (brace) { if (ch == '}') brace = false; continue; }
        if (ch == '{') { brace = true; body += ' '; continue; }
        if (ch == ';') { lineComment = true; body += ' '; continue; }
        if (ch == '(') { depth++; continue; }
        if (ch == ')') { if (depth) depth--; body += ' '; continue; }
        if (depth) continue;
        if (ch == '[') {
            size_t end = text.find(']', i);
            if (end == std::string::npos) end = text.size();
            std::string tag = text.substr(i, end - i);
            if (tag.compare(0, 5, "[FEN ") == 0) {
                size_t a = tag.find('"'), b = tag.rfind('"');
                if (a == std::string::npos || b <= a || !ParseFen(tag.substr(a + 1, b - a - 1), start)) {
                    error = "Не понял начальную позицию (FEN)";
                    return false;
                }
            }
            if (!moves.empty() || body.find_first_not_of(" \t\r\n") != std::string::npos) break; // Вторая партия
            i = end;
            continue;
        }
        body += ch;
    }

    Position p = start;
    std::istringstream in(body);
    std::string tok;
    while (in >> tok) {
        if (tok == "1-0" || tok == "0-1" || tok == "1/2-1/2" || tok == "*") break;
        if (tok[0] == '$') continue;
        size_t i = 0; // Отрезаем номер хода: "12.", "12...", "12.Nf3"
        while (i < tok.size() && isdigit((unsigned char)tok[i])) i++;
        if (i == tok.size()) continue;
        if (tok[i] == '.') { while (i < tok.size() && tok[i] == '.') i++; tok = tok.substr(i); }
        std::string want = CleanSan(tok);
        if (want.empty() || want == "e.p.") continue;

        bool found = false;
        for (const Move& m : LegalMoves(p)) {
            std::string longForm = SquareName(m.from) + SquareName(m.to);
            if (m.promo) longForm += (char)tolower(PIECE_LETTERS[(int)m.promo]);
            if (CleanSan(ToSan(p, m)) != want && longForm != want) continue;
            moves.push_back(m);
            p = Apply(p, m);
            found = true;
            break;
        }
        if (!found) {
            if (tok.size() > 12) tok = "";
            error = moves.empty() ? "В буфере обмена нет партии (PGN)"
                                  : "Не понял ход " + std::to_string(moves.size() / 2 + 1) + " " + tok;
            return false;
        }
    }
    if (moves.empty()) { error = "В буфере обмена нет партии (PGN)"; return false; }
    return true;
}

// ================================================================
// 3. БОТ
// ================================================================

const int MATE = 30000;
const int INF = 32000;
const int MAX_PLY = 64;
bool IsMate(int score) { return abs(score) > MATE - 1000; }

const int VALUE[7] = {0, 100, 320, 330, 500, 900, 0};

// Где фигурам стоять хорошо (с точки зрения белых, верхняя строка - 8-я горизонталь)
const int8_t PST[8][64] = {
    {0},
    { // Пешка
      0,  0,  0,  0,  0,  0,  0,  0,  50, 50, 50, 50, 50, 50, 50, 50,
     10, 10, 20, 30, 30, 20, 10, 10,   5,  5, 10, 25, 25, 10,  5,  5,
      0,  0,  0, 20, 20,  0,  0,  0,   5, -5,-10,  0,  0,-10, -5,  5,
      5, 10, 10,-20,-20, 10, 10,  5,   0,  0,  0,  0,  0,  0,  0,  0},
    { // Конь
    -50,-40,-30,-30,-30,-30,-40,-50, -40,-20,  0,  0,  0,  0,-20,-40,
    -30,  0, 10, 15, 15, 10,  0,-30, -30,  5, 15, 20, 20, 15,  5,-30,
    -30,  0, 15, 20, 20, 15,  0,-30, -30,  5, 10, 15, 15, 10,  5,-30,
    -40,-20,  0,  5,  5,  0,-20,-40, -50,-40,-30,-30,-30,-30,-40,-50},
    { // Слон
    -20,-10,-10,-10,-10,-10,-10,-20, -10,  0,  0,  0,  0,  0,  0,-10,
    -10,  0,  5, 10, 10,  5,  0,-10, -10,  5,  5, 10, 10,  5,  5,-10,
    -10,  0, 10, 10, 10, 10,  0,-10, -10, 10, 10, 10, 10, 10, 10,-10,
    -10,  5,  0,  0,  0,  0,  5,-10, -20,-10,-10,-10,-10,-10,-10,-20},
    { // Ладья
      0,  0,  0,  0,  0,  0,  0,  0,   5, 10, 10, 10, 10, 10, 10,  5,
     -5,  0,  0,  0,  0,  0,  0, -5,  -5,  0,  0,  0,  0,  0,  0, -5,
     -5,  0,  0,  0,  0,  0,  0, -5,  -5,  0,  0,  0,  0,  0,  0, -5,
     -5,  0,  0,  0,  0,  0,  0, -5,   0,  0,  0,  5,  5,  0,  0,  0},
    { // Ферзь
    -20,-10,-10, -5, -5,-10,-10,-20, -10,  0,  0,  0,  0,  0,  0,-10,
    -10,  0,  5,  5,  5,  5,  0,-10,  -5,  0,  5,  5,  5,  5,  0, -5,
      0,  0,  5,  5,  5,  5,  0, -5, -10,  5,  5,  5,  5,  5,  0,-10,
    -10,  0,  5,  0,  0,  0,  0,-10, -20,-10,-10, -5, -5,-10,-10,-20},
    { // Король в начале и середине игры: прячется
    -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30,
    -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30,
    -20,-30,-30,-40,-40,-30,-30,-20, -10,-20,-20,-20,-20,-20,-20,-10,
     20, 20,  0,  0,  0,  0, 20, 20,  20, 30, 10,  0,  0, 10, 30, 20},
    { // Король в эндшпиле: идет в центр
    -50,-40,-30,-20,-20,-30,-40,-50, -30,-20,-10,  0,  0,-10,-20,-30,
    -30,-10, 20, 30, 30, 20,-10,-30, -30,-10, 30, 40, 40, 30,-10,-30,
    -30,-10, 30, 40, 40, 30,-10,-30, -30,-10, 20, 30, 30, 20,-10,-30,
    -30,-30,  0,  0,  0,  0,-30,-30, -50,-30,-30,-30,-30,-30,-30,-50}};

// Оценка позиции в сотых долях пешки для стороны, которая ходит
int Evaluate(const Position& p) {
    int score = 0, phase = 0, bishops[2] = {0, 0}, king[2] = {0, 0}, material[2] = {0, 0};
    for (int s = 0; s < 64; s++) {
        int v = p.b[s];
        if (!v) continue;
        int type = abs(v), sign = v > 0 ? 1 : -1;
        bool w = v > 0;
        if (type == KING) { king[w] = s; continue; }
        material[w] += VALUE[type];
        if (type != PAWN) phase += VALUE[type];
        if (type == BISHOP) bishops[w]++;
        score += sign * (VALUE[type] + PST[type][w ? s : s ^ 56]);
        if (type == PAWN) { // Проходная пешка
            int x = s % 8, dir = w ? -1 : 1;
            bool passed = true;
            for (int y = s / 8 + dir; y > 0 && y < 7 && passed; y += dir)
                for (int f = std::max(0, x - 1); f <= std::min(7, x + 1); f++)
                    if (p.b[y * 8 + f] == -sign * PAWN) passed = false;
            int advanced = w ? 6 - s / 8 : s / 8 - 1;
            if (passed) score += sign * advanced * advanced * 4;
        }
    }
    score += 30 * ((bishops[1] >= 2) - (bishops[0] >= 2));
    phase = std::min(phase, 6400);
    int wk = king[1], bk = king[0] ^ 56;
    score += (phase * (PST[6][wk] - PST[6][bk]) + (6400 - phase) * (PST[7][wk] - PST[7][bk])) / 6400;

    // У соперника остался один король: загоняем его на край
    for (int w = 0; w < 2; w++) {
        if (material[!w] || material[w] < 500) continue;
        int lone = king[!w], mine = king[w];
        int dx = abs(2 * (lone % 8) - 7), dy = abs(2 * (lone / 8) - 7);
        int dist = abs(lone % 8 - mine % 8) + abs(lone / 8 - mine / 8);
        score += (w ? 1 : -1) * ((dx + dy) * 8 + (14 - dist) * 6);
    }
    return p.white ? score : -score;
}

struct SearchResult { int score = 0; Move best; int depth = 0; };

class Engine {
public:
    std::atomic<bool> stop{false};

    Engine() : table(1 << 19) {}

    // history - ключи позиций, которые уже были в партии (для повторений)
    SearchResult Think(const Position& p, const std::vector<uint64_t>& history, double seconds, int maxDepth) {
        keys = history;
        keys.push_back(p.key);
        nodes = 0;
        aborted = false;
        memset(killers, 0, sizeof killers);
        deadline = Clock::now() + std::chrono::microseconds((long long)(seconds * 1e6));
        SearchResult r;
        for (int d = 1; d <= maxDepth; d++) {
            canTimeout = d > 1;
            rootBest = Move();
            int score = Search(p, d, -INF, INF, 0, false);
            if (aborted) break;
            r.score = score; r.best = rootBest; r.depth = d;
            if (IsMate(score) && MATE - abs(score) <= d) break; // Мат найден, глубже не надо
        }
        return r;
    }

    // Ход для бота выбранного уровня (0..3)
    Move ChooseMove(const Position& p, const std::vector<uint64_t>& history, int level) {
        std::vector<Move> legal = LegalMoves(p);
        if (level == 0 && rand() % 100 < 60) return legal[rand() % legal.size()];
        bool opening = history.size() < 6;
        if (level == 3 && !opening) return Think(p, history, 1.2, 40).best;

        // Оцениваем каждый ход и добавляем случайность: слабый уровень ошибается чаще
        int depth = level <= 1 ? 0 : 2;
        int noise = level == 0 ? 200 : level == 1 ? 90 : opening ? 25 : 8;
        int bestVal = -INF * 2;
        Move best = legal[0];
        for (const Move& m : legal) {
            keys = history;
            keys.push_back(p.key);
            Position next = Apply(p, m);
            keys.push_back(next.key);
            aborted = false; canTimeout = false; nodes = 0;
            int val = -Search(next, depth, -INF, INF, 1, false);
            if (!IsMate(val)) val += rand() % (2 * noise + 1) - noise;
            if (stop) break;
            if (val > bestVal) { bestVal = val; best = m; }
        }
        return best;
    }

private:
    using Clock = std::chrono::steady_clock;
    enum { EXACT, LOWER, UPPER };
    struct Entry { uint64_t key = 0; int16_t score = 0; Move best; int8_t depth = -1, flag = 0; };

    std::vector<Entry> table;
    std::vector<uint64_t> keys;
    Move killers[MAX_PLY][2];
    Move rootBest;
    Clock::time_point deadline;
    long long nodes = 0;
    bool aborted = false, canTimeout = false;

    bool TimeIsUp() {
        if ((++nodes & 1023) == 0 && (stop || (canTimeout && Clock::now() > deadline))) aborted = true;
        return aborted;
    }

    // Последний ключ в keys - сама позиция p, ее сравниваем с предыдущими
    bool Repeated(const Position& p) {
        int n = (int)keys.size();
        for (int i = n - 3; i >= 0 && i >= n - 1 - p.half; i -= 2) if (keys[i] == p.key) return true;
        return false;
    }

    void Order(const Position& p, MoveList& list, Move first, int ply) {
        int score[256];
        for (int i = 0; i < list.n; i++) {
            const Move& m = list.m[i];
            int victim = abs(p.b[m.to]), s = 0;
            if (m == first) s = 1000000;
            else if (victim) s = 100000 + VALUE[victim] * 10 - abs(p.b[m.from]);
            else if (m.promo) s = 90000 + m.promo;
            else if (m == killers[ply][0]) s = 80000;
            else if (m == killers[ply][1]) s = 79999;
            else {
                int type = abs(p.b[m.from]);
                s = PST[type][p.white ? m.to : m.to ^ 56] - PST[type][p.white ? m.from : m.from ^ 56];
            }
            Move mv = m;
            int j = i - 1;
            for (; j >= 0 && score[j] < s; j--) { score[j + 1] = score[j]; list.m[j + 1] = list.m[j]; }
            score[j + 1] = s; list.m[j + 1] = mv;
        }
    }

    // Досчитываем размены до конца, чтобы не оценивать позицию посреди взятия
    int Quiesce(const Position& p, int alpha, int beta, int ply) {
        if (TimeIsUp()) return 0;
        int stand = Evaluate(p);
        if (ply >= MAX_PLY - 1 || stand >= beta) return stand;
        int best = stand;
        alpha = std::max(alpha, stand);
        MoveList list;
        Generate(p, list, true);
        Order(p, list, Move(), ply);
        for (const Move& m : list) {
            if (stand + VALUE[abs(p.b[m.to])] + (m.promo ? 800 : 0) + 200 < alpha && m.to != p.ep) continue;
            Position next = Apply(p, m);
            if (InCheck(next, p.white)) continue;
            int score = -Quiesce(next, -beta, -alpha, ply + 1);
            if (aborted) return 0;
            best = std::max(best, score);
            alpha = std::max(alpha, score);
            if (alpha >= beta) break;
        }
        return best;
    }

    int Search(const Position& p, int depth, int alpha, int beta, int ply, bool allowNull) {
        if (TimeIsUp()) return 0;
        bool check = InCheck(p, p.white);
        if (ply > 0) {
            if (Repeated(p) || InsufficientMaterial(p)) return 0;
            if (p.half >= 100 && !check) return 0;
            alpha = std::max(alpha, -MATE + ply);
            beta = std::min(beta, MATE - ply - 1);
            if (alpha >= beta) return alpha;
        }
        if (check) depth++;
        if (ply >= MAX_PLY - 1) return Evaluate(p);
        if (depth <= 0) return Quiesce(p, alpha, beta, ply);

        Entry& e = table[p.key & (table.size() - 1)];
        Move ttMove;
        if (e.key == p.key) {
            ttMove = e.best;
            if (ply > 0 && e.depth >= depth) {
                int s = e.score;
                if (IsMate(s)) s += s > 0 ? -ply : ply;
                if (e.flag == EXACT || (e.flag == LOWER && s >= beta) || (e.flag == UPPER && s <= alpha)) return s;
            }
        }

        // Если даже пропуск хода слишком хорош, глубоко считать незачем
        if (allowNull && !check && depth >= 3 && !IsMate(beta)) {
            bool pieces = false;
            for (int8_t v : p.b) { int t = p.white ? v : -v; if (t >= KNIGHT && t <= QUEEN) { pieces = true; break; } }
            if (pieces && Evaluate(p) >= beta) {
                Position next = p;
                if (next.ep >= 0) next.key ^= zob.ep[next.ep % 8];
                next.ep = -1; next.white = !next.white; next.key ^= zob.side; next.half = 0;
                keys.push_back(next.key);
                int s = -Search(next, depth - 3, -beta, -beta + 1, ply + 1, false);
                keys.pop_back();
                if (aborted) return 0;
                if (s >= beta) return IsMate(s) ? beta : s;
            }
        }

        MoveList list;
        Generate(p, list);
        Order(p, list, ttMove, ply);
        int best = -INF, alpha0 = alpha, count = 0;
        Move bestMove;
        for (const Move& m : list) {
            Position next = Apply(p, m);
            if (InCheck(next, p.white)) continue;
            count++;
            bool quiet = !p.b[m.to] && !m.promo;
            keys.push_back(next.key);
            int score;
            if (count == 1) {
                score = -Search(next, depth - 1, -beta, -alpha, ply + 1, true);
            } else {
                int reduce = (quiet && !check && depth >= 3 && count > 4) ? 1 + (count > 12) : 0;
                score = -Search(next, depth - 1 - reduce, -alpha - 1, -alpha, ply + 1, true);
                if (score > alpha && (reduce || score < beta))
                    score = -Search(next, depth - 1, -beta, -alpha, ply + 1, true);
            }
            keys.pop_back();
            if (aborted) return 0;
            if (score > best) {
                best = score; bestMove = m;
                if (ply == 0) rootBest = m;
            }
            alpha = std::max(alpha, score);
            if (alpha >= beta) {
                if (quiet && !(m == killers[ply][0])) { killers[ply][1] = killers[ply][0]; killers[ply][0] = m; }
                break;
            }
        }
        if (!count) return check ? -MATE + ply : 0; // Мат или пат

        int store = best;
        if (IsMate(store)) store += store > 0 ? ply : -ply;
        e.key = p.key; e.score = (int16_t)store; e.best = bestMove; e.depth = (int8_t)std::min(depth, 100);
        e.flag = best <= alpha0 ? UPPER : best >= beta ? LOWER : EXACT;
        return best;
    }
};

// ================================================================
// 4. ПАРТИЯ И РАЗБОР ХОДОВ
// ================================================================

struct Analysis { bool done = false; int score = 0; Move best; }; // score: больше нуля - лучше белым

enum Verdict { V_NONE, V_BEST, V_GOOD, V_INACCURACY, V_MISTAKE, V_BLUNDER };

struct Game {
    std::vector<Position> pos;   // Позиций на одну больше, чем ходов
    std::vector<Move> moves;
    std::vector<std::string> san;
    std::vector<Analysis> an;

    int Count() const { return (int)moves.size(); }
    const Position& Last() const { return pos.back(); }

    void Reset(const Position& start) {
        pos = {start}; moves.clear(); san.clear(); an.clear();
        an.push_back(Quick(start));
    }
    void Play(Move m) {
        san.push_back(ToSan(Last(), m));
        moves.push_back(m);
        pos.push_back(Apply(Last(), m));
        an.push_back(Quick(Last()));
    }
    void Truncate(int n) {
        pos.resize(n + 1); moves.resize(n); san.resize(n); an.resize(n + 1);
    }
    std::vector<uint64_t> History(int i) const {
        std::vector<uint64_t> h;
        for (int k = 0; k < i; k++) h.push_back(pos[k].key);
        return h;
    }
    // Мат и пат понятны без бота
    static Analysis Quick(const Position& p) {
        Analysis a;
        if (!LegalMoves(p).empty()) return a;
        a.done = true;
        if (InCheck(p, p.white)) a.score = p.white ? -MATE : MATE;
        return a;
    }
    // Пустая строка - игра продолжается
    std::string Result(std::string* code = nullptr) const {
        std::string dummy;
        std::string& c = code ? *code : dummy;
        const Position& p = Last();
        c = "1/2-1/2";
        if (LegalMoves(p).empty()) {
            if (!InCheck(p, p.white)) return "Пат. Ничья";
            c = p.white ? "0-1" : "1-0";
            return p.white ? "Мат! Победили черные" : "Мат! Победили белые";
        }
        if (InsufficientMaterial(p)) return "Ничья: не хватает фигур для мата";
        if (p.half >= 100) return "Ничья по правилу 50 ходов";
        int same = 0;
        for (const Position& q : pos) same += q.key == p.key;
        if (same >= 3) return "Ничья: позиция повторилась 3 раза";
        c = "*";
        return "";
    }
};

// Шансы белых на победу в процентах (формула, которую использует Lichess)
double WinChance(int score) {
    double cp = std::clamp(IsMate(score) ? (score > 0 ? 1000 : -1000) : score, -1000, 1000);
    return 100.0 / (1.0 + exp(-0.00368208 * cp));
}

// Точность хода в процентах: формула Lichess (lichess.org/page/accuracy)
double AccuracyFromLoss(double loss) {
    return std::clamp(103.1668 * exp(-0.04354 * std::max(loss, 0.0)) - 3.1669, 0.0, 100.0);
}
double WinLoss(const Game& g, int i) { // Сколько процентов шансов потерял ход i
    double loss = WinChance(g.an[i].score) - WinChance(g.an[i + 1].score);
    return g.pos[i].white ? loss : -loss;
}
double MoveAccuracy(const Game& g, int i) {
    return g.moves[i] == g.an[i].best ? 100 : AccuracyFromLoss(WinLoss(g, i));
}

// Точность за всю партию. Острые моменты весят больше спокойных. -1, если ходов еще нет
double GameAccuracy(const Game& g, bool white) {
    int n = 0; // Берем начало партии, которое уже разобрано
    while (n < g.Count() && g.an[n].done && g.an[n + 1].done) n++;
    int window = std::clamp(n / 10, 2, 8);
    double sum = 0, weights = 0, inverse = 0;
    int count = 0;
    for (int i = 0; i < n; i++) {
        if (g.pos[i].white != white) continue;
        int from = std::max(0, i + 2 - window), size = std::min(window, n + 1 - from);
        double mean = 0, var = 0;
        for (int k = from; k < from + size; k++) mean += WinChance(g.an[k].score) / size;
        for (int k = from; k < from + size; k++) var += pow(WinChance(g.an[k].score) - mean, 2) / size;
        double weight = std::clamp(sqrt(var), 0.5, 12.0), acc = MoveAccuracy(g, i);
        sum += acc * weight; weights += weight;
        inverse += 1 / std::max(acc, 1.0);
        count++;
    }
    return count ? (sum / weights + count / inverse) / 2 : -1;
}

Verdict Judge(const Game& g, int i) {
    if (i < 0 || i >= g.Count() || !g.an[i].done || !g.an[i + 1].done) return V_NONE;
    if (g.moves[i] == g.an[i].best || g.san[i].back() == '#') return V_BEST;
    double loss = WinLoss(g, i);
    if (loss >= 15) return V_BLUNDER;
    if (loss >= 10) return V_MISTAKE;
    if (loss >= 5) return V_INACCURACY;
    return V_GOOD;
}

std::string ScoreText(int score) {
    if (abs(score) == MATE) return score > 0 ? "1-0" : "0-1";
    if (IsMate(score)) return std::string(score > 0 ? "+" : "-") + "M" + std::to_string((MATE - abs(score) + 1) / 2);
    char buf[16];
    snprintf(buf, sizeof buf, "%+.1f", score / 100.0);
    return buf;
}

std::string MoveNumber(const Game& g, int i) {
    int first = g.pos[0].white ? 0 : 1;
    int n = (i + first) / 2 + 1;
    return std::to_string(n) + (g.pos[i].white ? ". " : "... ");
}

std::string ToPgn(const Game& g, const std::string& white, const std::string& black) {
    std::string code;
    g.Result(&code);
    char date[16];
    time_t now = time(nullptr);
    strftime(date, sizeof date, "%Y.%m.%d", localtime(&now));
    std::string s = "[Event \"Chess Trainer\"]\n[Site \"?\"]\n[Date \"" + std::string(date) + "\"]\n[Round \"?\"]\n[White \"" +
                    white + "\"]\n[Black \"" + black + "\"]\n[Result \"" + code + "\"]\n";
    std::string fen = ToFen(g.pos[0]);
    if (fen != START_FEN) s += "[SetUp \"1\"]\n[FEN \"" + fen + "\"]\n";
    s += "\n";
    size_t line = 0;
    for (int i = 0; i <= g.Count(); i++) {
        std::string t = i == g.Count() ? code : (g.pos[i].white || i == 0 ? MoveNumber(g, i) : "") + g.san[i];
        if (line + t.size() > 78) { s += "\n"; line = 0; }
        s += t + " ";
        line += t.size() + 1;
    }
    s.back() = '\n';
    return s;
}

// --- Дебюты: сама таблица лежит в конце файла ---
struct OpeningLine { const char* eco; int name; const char* moves; };
extern const char* const OPENING_NAMES[];
extern const OpeningLine OPENINGS[];
extern const int OPENINGS_COUNT;

// Последний известный дебют среди позиций 0..upTo. Ищем по позиции, поэтому перестановка ходов не мешает
const OpeningLine* FindOpening(const Game& g, int upTo) {
    static const std::unordered_map<uint64_t, const OpeningLine*> book = [] {
        std::unordered_map<uint64_t, const OpeningLine*> b;
        Position start;
        ParseFen(START_FEN, start);
        for (int i = 0; i < OPENINGS_COUNT; i++) {
            Position p = start;
            for (const char* s = OPENINGS[i].moves; *s; s += 4) {
                Move m;
                m.from = (int8_t)(('8' - s[1]) * 8 + s[0] - 'a');
                m.to = (int8_t)(('8' - s[3]) * 8 + s[2] - 'a');
                p = Apply(p, m);
            }
            b[p.key] = &OPENINGS[i];
        }
        return b;
    }();
    for (int i = upTo; i > 0; i--) {
        auto it = book.find(g.pos[i].key);
        if (it != book.end()) return it->second;
    }
    return nullptr;
}

// ================================================================
// 5. ФОНОВЫЙ ПОТОК: бот думает, а окно не зависает
// ================================================================

struct Job { bool botMove = false; int id = 0, index = 0, level = 0; Position pos; std::vector<uint64_t> history; };
struct JobResult { Job job; Move move; Analysis analysis; };

class Worker {
public:
    Worker() : thread([this] { Run(); }) {}
    ~Worker() {
        { std::lock_guard<std::mutex> l(mutex); quit = true; engine.stop = true; }
        cv.notify_all();
        thread.join();
    }
    bool Busy() { std::lock_guard<std::mutex> l(mutex); return hasJob || running || hasResult; }
    void Start(const Job& j) {
        { std::lock_guard<std::mutex> l(mutex); job = j; hasJob = true; engine.stop = false; }
        cv.notify_all();
    }
    void Cancel() { std::lock_guard<std::mutex> l(mutex); hasJob = false; engine.stop = true; }
    bool Take(JobResult& r) {
        std::lock_guard<std::mutex> l(mutex);
        if (!hasResult) return false;
        r = result; hasResult = false;
        return true;
    }

private:
    Engine engine;
    std::mutex mutex;
    std::condition_variable cv;
    Job job;
    JobResult result;
    bool hasJob = false, running = false, hasResult = false, quit = false;
    std::thread thread; // Должен быть последним: запускается, когда остальное готово

    void Run() {
        srand((unsigned)time(nullptr));
        std::unique_lock<std::mutex> l(mutex);
        while (true) {
            cv.wait(l, [this] { return hasJob || quit; });
            if (quit) return;
            JobResult r;
            r.job = job;
            hasJob = false; running = true;
            l.unlock();
            if (r.job.botMove) {
                r.move = engine.ChooseMove(r.job.pos, r.job.history, r.job.level);
            } else {
                SearchResult s = engine.Think(r.job.pos, r.job.history, 0.4, 30);
                r.analysis.done = true;
                r.analysis.best = s.best;
                r.analysis.score = r.job.pos.white ? s.score : -s.score;
            }
            l.lock();
            result = r; hasResult = true; running = false;
        }
    }
};

// ================================================================
// 6. ИНТЕРФЕЙС
// ================================================================

const int VIEW_W = 1120, VIEW_H = 700; // Размер макета; окно можно растягивать
const float SQ = 80, BX = 56, BY = 30;  // Доска
const float PX = 720, PW = 380;         // Правая панель

const Color C_BG = {22, 26, 33, 255}, C_PANEL = {33, 39, 49, 255}, C_LINE = {55, 64, 79, 255};
const Color C_TEXT = {232, 236, 241, 255}, C_DIM = {150, 161, 177, 255}, C_ACCENT = {79, 163, 146, 255};
const Color C_LIGHT = {236, 226, 206, 255}, C_DARK = {101, 138, 134, 255};
const Color C_LAST = {240, 200, 70, 120}, C_ARROW = {48, 160, 90, 215};

const char* VERDICT_NAMES[] = {"", "лучший ход", "хороший ход", "неточность", "ошибка", "зевок"};
const char* VERDICT_MARKS[] = {"", "", "", "?!", "?", "??"};
const Color VERDICT_COLORS[] = {{150, 161, 177, 255}, {98, 190, 120, 255}, {130, 175, 150, 255},
                                {232, 196, 84, 255}, {236, 146, 62, 255}, {230, 84, 84, 255}};

Font uiFont, pieceFont;
bool hasPieceFont = false;
Texture2D pieceTex[2][7];
float pieceGlyphMax = 1;

// Берем шрифт из системы: в стандартном шрифте raylib нет русских букв и фигур
Font LoadSystemFont(std::vector<const char*> paths, int size, std::vector<int> codes, bool& ok) {
    ok = false;
    for (const char* path : paths) {
        if (!FileExists(path)) continue;
        Font f = LoadFontEx(path, size, codes.data(), (int)codes.size());
        if (f.texture.id == 0 || f.texture.id == GetFontDefault().texture.id) continue;
        int g = GetGlyphIndex(f, codes.back());
        if (f.glyphs[g].value != codes.back() || f.recs[g].width < 2) { UnloadFont(f); continue; }
        GenTextureMipmaps(&f.texture);
        SetTextureFilter(f.texture, TEXTURE_FILTER_TRILINEAR);
        ok = true;
        return f;
    }
    return GetFontDefault();
}

void LoadAssets() {
    std::vector<int> codes;
    for (int c = 32; c < 127; c++) codes.push_back(c);
    for (int c : {0xAB, 0xBB, 0x401, 0x451}) codes.push_back(c); // Кавычки, Ё, ё
    for (int c = 0x410; c <= 0x44F; c++) codes.push_back(c);
    bool ok;
    uiFont = LoadSystemFont({"C:/Windows/Fonts/segoeui.ttf", "C:/Windows/Fonts/arial.ttf",
                             "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", "/System/Library/Fonts/Supplemental/Arial.ttf"},
                            36, codes, ok);
    pieceFont = LoadSystemFont({"C:/Windows/Fonts/seguisym.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
                                "/System/Library/Fonts/Apple Symbols.ttf"},
                               128, {0x265A, 0x265B, 0x265C, 0x265D, 0x265E, 0x265F}, hasPieceFont);
    if (hasPieceFont)
        for (int i = 0; i < 6; i++)
            pieceGlyphMax = std::max({pieceGlyphMax, pieceFont.recs[i].width, pieceFont.recs[i].height});

    // Свои картинки, если рядом лежит папка resources
    const char* names[] = {"", "pawn", "knight", "bishop", "rook", "queen", "king"};
    for (int c = 0; c < 2; c++) {
        for (int t = PAWN; t <= KING; t++) {
            const char* path = TextFormat("resources/%s_%s.png", c ? "w" : "b", names[t]);
            if (!FileExists(path)) continue;
            pieceTex[c][t] = LoadTexture(path);
            SetTextureFilter(pieceTex[c][t], TEXTURE_FILTER_BILINEAR);
        }
    }
}

float TextW(const std::string& s, float size) { return MeasureTextEx(uiFont, s.c_str(), size, 0).x; }
void Text(const std::string& s, float x, float y, float size, Color c) {
    DrawTextEx(uiFont, s.c_str(), {x, y}, size, 0, c);
}

// Текст с переносом по словам. Возвращает y следующей строки
float TextWrap(const std::string& s, float x, float y, float width, float size, Color c) {
    std::istringstream in(s);
    std::string word, line;
    while (in >> word) {
        std::string t = line.empty() ? word : line + " " + word;
        if (!line.empty() && TextW(t, size) > width) { Text(line, x, y, size, c); y += size + 3; line = word; }
        else line = t;
    }
    if (!line.empty()) { Text(line, x, y, size, c); y += size + 3; }
    return y;
}

// Фигура в квадрате с центром (cx, cy)
void DrawPiece(int piece, float cx, float cy, float size) {
    bool white = piece > 0;
    int type = abs(piece);
    Texture2D tex = pieceTex[white][type];
    if (tex.id > 0) {
        DrawTexturePro(tex, {0, 0, (float)tex.width, (float)tex.height},
                       {cx - size / 2, cy - size / 2, size, size}, {0, 0}, 0, WHITE);
        return;
    }
    Color fill = white ? Color{252, 250, 244, 255} : Color{38, 40, 46, 255};
    Color edge = white ? Color{38, 40, 46, 255} : Color{225, 228, 232, 255};
    if (hasPieceFont) {
        const int order[] = {0, 5, 4, 3, 2, 1, 0}; // Порядок символов: король, ферзь, ладья, слон, конь, пешка
        Rectangle src = pieceFont.recs[order[type]];
        float k = size * 0.80f / pieceGlyphMax;
        float w = src.width * k, h = src.height * k;
        float lift = (size * 0.80f - h) * 0.35f; // Низкие фигуры приподнимаем, чтобы стояли ближе к центру клетки
        Rectangle dst = {cx - w / 2, cy + size * 0.40f - h - lift, w, h};
        float o = size * (white ? 0.022f : 0.014f);
        for (int i = 0; i < 12; i++) {
            float a = i * PI / 6;
            DrawTexturePro(pieceFont.texture, src, {dst.x + cosf(a) * o, dst.y + sinf(a) * o, dst.width, dst.height}, {0, 0}, 0, edge);
        }
        DrawTexturePro(pieceFont.texture, src, dst, {0, 0}, 0, fill);
        return;
    }
    const char letter[2] = {PIECE_LETTERS[type], 0};
    DrawCircle((int)cx, (int)cy, size * 0.40f, edge);
    DrawCircle((int)cx, (int)cy, size * 0.37f, fill);
    Text(letter, cx - TextW(letter, size / 2) / 2, cy - size / 4, size / 2, edge);
}

enum Action { A_NONE, A_LEVEL, A_FIRST, A_PREV, A_NEXT, A_LAST, A_HINT, A_BACK, A_NEW, A_SIDE, A_PASTE, A_COPY, A_GOTO };

struct App {
    Game game;
    Worker worker;
    int jobId = 0;          // Меняется, когда партия изменилась "задним числом"
    int view = 0;           // Какую позицию показываем
    int level = 1;          // 0..3 - бот, 4 - без бота
    bool humanWhite = true;
    int sel = -1;
    bool dragging = false;
    int promoFrom = -1, promoTo = -1;
    bool hint = false;
    std::string over;       // Чем закончилась партия
    std::string toast; double toastUntil = 0;
    float bar = 0.5f, scroll = 0;
    int shownView = -1;
    std::vector<Move> legal; // Ходы в последней позиции
    Vector2 mouse = {0, 0};
    Action action = A_NONE; int actionArg = 0;

    App() { NewGame(); }

    bool Bot() const { return level < 4; }
    bool Live() const { return view == game.Count(); }
    bool BotTurn() const { return Bot() && over.empty() && game.Last().white != humanWhite; }
    bool HumanCanMove() const { return Live() && over.empty() && !BotTurn(); }
    void Toast(const std::string& s) { toast = s; toastUntil = GetTime() + 4; }

    void Changed() {
        over = game.Result();
        legal = LegalMoves(game.Last());
        view = game.Count();
        sel = promoFrom = -1;
        dragging = hint = false;
    }
    void NewGame() {
        Position p;
        ParseFen(START_FEN, p);
        worker.Cancel(); jobId++;
        game.Reset(p);
        Changed();
    }
    void Play(Move m) { game.Play(m); Changed(); }
    void CutTo(int n) { worker.Cancel(); jobId++; game.Truncate(n); Changed(); }

    void TakeBack() {
        if (!Live()) { CutTo(view); return; }
        int n = game.Count();
        if (n == 0) return;
        n--;
        while (Bot() && n > 0 && game.pos[n].white != humanWhite) n--;
        CutTo(n);
    }

    void Paste() {
        const char* t = GetClipboardText();
        Position start;
        std::vector<Move> moves;
        std::string error;
        if (!t || !ParseGame(t, start, moves, error)) {
            Toast(error.empty() ? "Буфер обмена пуст" : error);
            return;
        }
        worker.Cancel(); jobId++;
        level = 4;
        game.Reset(start);
        for (const Move& m : moves) game.Play(m);
        Changed();
        if (!moves.empty()) view = 0;
        Toast(moves.empty() ? "Позиция загружена" : "Партия загружена. Листайте стрелками");
    }

    // Раздаем работу фоновому потоку: оценка текущей позиции, ход бота, потом остальная партия
    void Update() {
        JobResult r;
        if (worker.Take(r) && r.job.id == jobId) {
            if (!r.job.botMove) game.an[r.job.index] = r.analysis;
            else if (BotTurn() && r.job.index == game.Count()) {
                int keep = view;
                bool live = Live();
                game.Play(r.move);
                int s = sel;
                Changed();
                if (!live) { view = keep; sel = s; }
            }
        }
        if (worker.Busy()) return;

        int target = -1;
        auto want = [&](int i) { if (target < 0 && i >= 0 && i <= game.Count() && !game.an[i].done) target = i; };
        want(view);
        want(view - 1);
        want(game.Count());
        Job j;
        j.id = jobId;
        if (target < 0 && BotTurn()) {
            j.botMove = true; j.level = level;
            target = game.Count();
        }
        for (int i = 0; i <= game.Count(); i++) want(i);
        if (target < 0) return;
        j.index = target;
        j.pos = game.pos[target];
        j.history = game.History(target);
        worker.Start(j);
    }

    void TryMove(int from, int to) {
        for (const Move& m : legal) {
            if (m.from != from || m.to != to) continue;
            if (m.promo) { promoFrom = from; promoTo = to; sel = -1; dragging = false; }
            else Play(m);
            return;
        }
    }

    // --- Доска ---
    Vector2 Center(int s) const {
        int x = s % 8, y = s / 8;
        if (!humanWhite) { x = 7 - x; y = 7 - y; }
        return {BX + x * SQ + SQ / 2, BY + y * SQ + SQ / 2};
    }
    int SquareAt(Vector2 m) const {
        int x = (int)floorf((m.x - BX) / SQ), y = (int)floorf((m.y - BY) / SQ);
        if (!OnBoard(x, y)) return -1;
        return humanWhite ? y * 8 + x : (7 - y) * 8 + 7 - x;
    }
    void Mark(int s, Color c) const { Vector2 v = Center(s); DrawRectangleRec({v.x - SQ / 2, v.y - SQ / 2, SQ, SQ}, c); }

    void Arrow(Move m, Color c) const {
        Vector2 a = Center(m.from), b = Center(m.to);
        float dx = b.x - a.x, dy = b.y - a.y, len = sqrtf(dx * dx + dy * dy);
        dx /= len; dy /= len;
        Vector2 s = {a.x + dx * 22, a.y + dy * 22}, e = {b.x - dx * 26, b.y - dy * 26}, tip = {b.x - dx * 2, b.y - dy * 2};
        DrawLineEx(s, e, 12, c);
        DrawTriangle(tip, {e.x + dy * 19, e.y - dx * 19}, {e.x - dy * 19, e.y + dx * 19}, c);
    }

    void HandleBoard() {
        if (promoFrom >= 0) {
            int pick = 0;
            for (int i = 0; i < 4; i++) {
                if (IsKeyPressed(KEY_ONE + i)) pick = QUEEN - i;
                if (IsMouseButtonPressed(MOUSE_LEFT_BUTTON) && CheckCollisionPointRec(mouse, PromoRect(i))) pick = QUEEN - i;
            }
            if (pick) {
                Move m; m.from = (int8_t)promoFrom; m.to = (int8_t)promoTo; m.promo = (int8_t)pick;
                Play(m);
            } else if (IsMouseButtonPressed(MOUSE_LEFT_BUTTON) || IsKeyPressed(KEY_ESCAPE)) promoFrom = -1;
            return;
        }
        int s = SquareAt(mouse);
        if (IsMouseButtonPressed(MOUSE_LEFT_BUTTON) && s >= 0) {
            if (!Live()) { Toast("Это просмотр. Нажмите >| или «Играть отсюда»"); return; }
            if (!HumanCanMove()) return;
            int v = game.Last().b[s];
            if (v && (v > 0) == game.Last().white) { sel = s; dragging = true; }
            else if (sel >= 0) { int from = sel; sel = -1; TryMove(from, s); }
        }
        if (IsMouseButtonReleased(MOUSE_LEFT_BUTTON) && dragging) {
            dragging = false;
            if (sel >= 0 && s >= 0 && s != sel && HumanCanMove()) TryMove(sel, s);
        }
    }

    Rectangle PromoRect(int i) const { return {BX + SQ * 2 + i * SQ, BY + SQ * 3.5f, SQ, SQ}; }

    void DrawBoard() {
        const Position& p = game.pos[view];
        for (int s = 0; s < 64; s++) Mark(s, (s % 8 + s / 8) % 2 == 0 ? C_LIGHT : C_DARK);
        if (view > 0) { Mark(game.moves[view - 1].from, C_LAST); Mark(game.moves[view - 1].to, C_LAST); }
        if (sel >= 0 && Live()) Mark(sel, {79, 163, 146, 170});
        if (InCheck(p, p.white)) Mark(FindKing(p, p.white), {225, 60, 60, 170});

        for (int i = 0; i < 8; i++) { // Буквы и цифры
            int file = humanWhite ? i : 7 - i, rank = humanWhite ? 8 - i : i + 1;
            Text(std::string(1, (char)('a' + file)), BX + i * SQ + SQ - 13, BY + 8 * SQ - 20, 17, i % 2 ? C_DARK : C_LIGHT);
            Text(std::to_string(rank), BX + 4, BY + i * SQ + 2, 17, i % 2 ? C_LIGHT : C_DARK);
        }
        for (int s = 0; s < 64; s++) {
            if (!p.b[s] || (dragging && s == sel)) continue;
            Vector2 v = Center(s);
            DrawPiece(p.b[s], v.x, v.y, SQ);
        }
        if (sel >= 0 && Live()) { // Куда можно пойти
            for (const Move& m : legal) {
                if (m.from != sel) continue;
                Vector2 v = Center(m.to);
                if (p.b[m.to]) DrawRing(v, 33, 38, 0, 360, 40, {20, 60, 55, 150});
                else DrawCircleV(v, 11, {20, 60, 55, 130});
            }
        }
        // Стрелка лучшего хода: по подсказке, а при разборе - если сыграли не лучшее
        const Analysis& a = game.an[view];
        bool review = !Live() && !(a.best == game.moves[view]);
        if (a.done && a.best.Valid() && (hint || review)) Arrow(a.best, C_ARROW);

        if (dragging && sel >= 0) DrawPiece(p.b[sel], mouse.x, mouse.y, SQ * 1.1f);
        if (promoFrom >= 0) {
            DrawRectangleRec({BX, BY, SQ * 8, SQ * 8}, Fade(BLACK, 0.55f));
            for (int i = 0; i < 4; i++) {
                Rectangle r = PromoRect(i);
                DrawRectangleRec(r, CheckCollisionPointRec(mouse, r) ? C_ACCENT : C_LIGHT);
                DrawPiece((QUEEN - i) * (p.white ? 1 : -1), r.x + SQ / 2, r.y + SQ / 2, SQ);
            }
        }
    }

    void DrawEvalBar() {
        const Analysis& a = game.an[view];
        if (a.done) {
            float want = abs(a.score) == MATE ? (a.score > 0 ? 1.0f : 0.0f) : (float)WinChance(a.score) / 100;
            bar += (want - bar) * std::min(1.0f, GetFrameTime() * 8);
        }
        Rectangle r = {16, BY, 28, SQ * 8};
        DrawRectangleRec(r, {52, 56, 64, 255});
        float h = r.height * bar;
        DrawRectangleRec({r.x, humanWhite ? r.y + r.height - h : r.y, r.width, h}, {240, 238, 232, 255});
        DrawRectangleRec({r.x, r.y + r.height / 2 - 1, r.width, 2}, C_ACCENT);
        std::string t = a.done ? ScoreText(a.score) : "...";
        Text(t, r.x + r.width / 2 - TextW(t, 15) / 2, BY + SQ * 8 + 5, 15, C_TEXT);
    }

    // --- Правая панель ---
    void Button(float x, float y, float w, const std::string& label, Action a, int arg = 0, bool on = false, bool enabled = true) {
        Rectangle r = {x, y, w, 30};
        bool hover = enabled && CheckCollisionPointRec(mouse, r);
        DrawRectangleRounded(r, 0.3f, 6, on ? C_ACCENT : hover ? C_LINE : C_PANEL);
        Color c = !enabled ? C_LINE : on ? WHITE : C_TEXT;
        Text(label, x + w / 2 - TextW(label, 17) / 2, y + 6, 17, c);
        if (hover && IsMouseButtonPressed(MOUSE_LEFT_BUTTON)) { action = a; actionArg = arg; }
    }

    // Какой ход обсуждает тренер: в игре с ботом - последний ход человека
    int CoachMove() const {
        int i = view - 1;
        if (Bot() && Live() && i >= 0 && game.pos[i].white != humanWhite) i--;
        return i;
    }

    void DrawCoach() {
        Rectangle r = {PX, 108, PW, 136};
        DrawRectangleRounded(r, 0.08f, 6, C_PANEL);
        float x = PX + 16, w = PW - 28, y = 116;
        int i = CoachMove();

        if (Live() && !over.empty()) { Text(over, x, y, 19, C_ACCENT); y += 25; }
        if (i < 0) {
            if (over.empty()) {
                Text("Тренер", x, y, 20, C_TEXT);
                TextWrap(level == 4 ? "Ходите за обе стороны или вставьте свою партию (Ctrl+V). Каждый ход я оценю."
                                    : "Сделайте ход, и я скажу, насколько он хорош. Нужна помощь? Нажмите «Подсказка».",
                         x, y + 28, w, 17, C_DIM);
            }
            return;
        }
        Verdict v = Judge(game, i);
        std::string head = MoveNumber(game, i) + game.san[i];
        if (v == V_NONE) { Text(head + "  думаю...", x, y, 20, C_TEXT); return; }

        DrawRectangleRounded({PX, 108, 6, 136}, 1, 4, VERDICT_COLORS[v]);
        Text(head + VERDICT_MARKS[v], x, y, 20, C_TEXT);
        Text(VERDICT_NAMES[v], x + TextW(head + VERDICT_MARKS[v], 20) + 12, y, 20, VERDICT_COLORS[v]);
        y += 27;

        const Analysis &before = game.an[i], &after = game.an[i + 1];
        bool white = game.pos[i].white;
        if (v != V_BEST && before.best.Valid()) {
            bool missed = IsMate(before.score) && (before.score > 0) == white && !(IsMate(after.score) && (after.score > 0) == white);
            y = TextWrap((missed ? "Упущен мат! Лучше: " : v == V_GOOD ? "Чуть точнее: " : "Лучше было: ") + ToSan(game.pos[i], before.best),
                         x, y, w, 17, C_TEXT);
        }
        if (v >= V_INACCURACY && after.best.Valid())
            y = TextWrap("Соперник может ответить " + ToSan(game.pos[i + 1], after.best), x, y, w, 17, C_TEXT);
        if (v == V_BEST) y = TextWrap("Так держать: сильнее хода я не вижу.", x, y, w, 17, C_DIM);
        if (y < 226) {
            Text("Оценка: " + ScoreText(before.score) + "  >  " + ScoreText(after.score), x, y, 17, C_DIM);
            std::string acc = "Точность " + std::to_string((int)round(MoveAccuracy(game, i))) + "%";
            Text(acc, PX + PW - 14 - TextW(acc, 17), y, 17, VERDICT_COLORS[v]);
        }
    }

    void DrawOpening() {
        const OpeningLine* o = FindOpening(game, view);
        std::string name = o ? OPENING_NAMES[o->name] : "Дебют", detail = o ? "" : "Название появится после первых ходов";
        size_t cut = name.find(": ");
        if (cut != std::string::npos) { detail = name.substr(cut + 2); name = name.substr(0, cut); }
        float w = PW - 28;
        if (o) Text(o->eco, PX + PW - 14 - TextW(o->eco, 16), detail.empty() ? 271 : 261, 16, C_DIM);
        Text(name, PX + 14, detail.empty() ? 270 : 260, 17, C_ACCENT);
        float size = std::min(15.0f, 15 * w / std::max(1.0f, TextW(detail, 15))); // Длинное название чуть мельче
        Text(detail, PX + 14, 282, size, C_DIM);
        DrawRectangleRec({PX + 14, 304, w, 1}, C_LINE);
    }

    void DrawMoves() {
        const float rowH = 26;
        DrawRectangleRounded({PX, 254, PW, 222}, 0.05f, 6, C_PANEL);
        DrawOpening();
        Rectangle r = {PX, 306, PW, 170}; // Список ходов под названием дебюта
        int first = game.pos[0].white ? 0 : 1;
        int rows = (game.Count() + first + 1) / 2;
        float maxScroll = std::max(0.0f, rows * rowH - (r.height - 14));
        if (CheckCollisionPointRec(mouse, r)) scroll -= GetMouseWheelMove() * rowH * 2;
        if (shownView != view) { // Держим текущий ход на виду
            shownView = view;
            float y = ((std::max(view, 1) - 1 + first) / 2) * rowH;
            scroll = std::min(scroll, y);
            scroll = std::max(scroll, y - (r.height - 14 - rowH));
        }
        scroll = std::clamp(scroll, 0.0f, maxScroll);
        if (!game.Count()) { Text("Здесь появятся ходы", PX + 14, 316, 17, C_DIM); return; }

        for (int i = 0; i < game.Count(); i++) {
            int row = (i + first) / 2;
            float y = r.y + 7 + row * rowH - scroll;
            if (y < r.y + 5 || y + rowH > r.y + r.height + 1) continue; // Показываем только целые строки
            bool white = game.pos[i].white;
            float x = PX + (white ? 56 : 212);
            if (white || i == 0) Text(std::to_string(row + 1) + ".", PX + 14, y + 4, 17, C_DIM);
            Rectangle cell = {x, y, 150, rowH - 2};
            bool hover = CheckCollisionPointRec(mouse, cell);
            if (view == i + 1 || hover) DrawRectangleRounded(cell, 0.3f, 4, view == i + 1 ? Fade(C_ACCENT, 0.55f) : C_LINE);
            if (hover && IsMouseButtonPressed(MOUSE_LEFT_BUTTON)) { action = A_GOTO; actionArg = i + 1; }
            Verdict v = Judge(game, i);
            DrawCircleV({x + 13, y + 13}, 4, VERDICT_COLORS[v]);
            Text(game.san[i] + VERDICT_MARKS[v], x + 25, y + 4, 17, v >= V_INACCURACY ? VERDICT_COLORS[v] : C_TEXT);
        }
        if (maxScroll > 0) {
            float h = r.height * r.height / (rows * rowH + 14);
            DrawRectangleRounded({r.x + r.width - 7, r.y + (r.height - h) * scroll / maxScroll, 4, h}, 1, 4, C_LINE);
        }
    }

    void DrawSummary() {
        int n[2][6] = {}, done = 0;
        for (int i = 0; i < game.Count(); i++) n[game.pos[i].white][Judge(game, i)]++;
        for (const Analysis& a : game.an) done += a.done;
        for (int side = 0; side < 2; side++) {
            const int* c = n[!side];
            float y = 483 + side * 22.0f, x = PX + 14;
            Text(side ? "Черные" : "Белые", x, y, 15, C_TEXT);
            x += 60;
            double acc = GameAccuracy(game, !side);
            char buf[16] = "-";
            if (acc >= 0) snprintf(buf, sizeof buf, "%.1f%%", acc);
            Text(buf, x, y - 1, 17, acc < 0 ? C_DIM : acc >= 85 ? VERDICT_COLORS[V_BEST] : acc >= 65 ? VERDICT_COLORS[V_INACCURACY] : VERDICT_COLORS[V_MISTAKE]);
            x += 62;
            for (int v = V_INACCURACY; v <= V_BLUNDER; v++) {
                const char* names[] = {"неточности", "ошибки", "зевки"};
                std::string t = std::string(names[v - V_INACCURACY]) + " " + std::to_string(c[v]);
                Text(t, x, y, 15, c[v] ? VERDICT_COLORS[v] : C_DIM);
                x += v == V_INACCURACY ? 104 : 78;
            }
        }
        if (done < (int)game.an.size() && game.Count() > 1) // Полоска: сколько ходов уже разобрано
            DrawRectangleRec({PX, 529, PW * done / game.an.size(), 3}, C_ACCENT);
    }

    void DrawPanel() {
        Text("Шахматный тренер", PX, 26, 26, C_TEXT);
        std::string status = !Live() ? "Просмотр" : !over.empty() ? "Партия окончена" : BotTurn() ? "Бот думает..."
                             : level == 4 ? (game.Last().white ? "Ход белых" : "Ход черных") : "Ваш ход";
        Text(status, PX + PW - TextW(status, 17), 33, 17, HumanCanMove() ? C_ACCENT : C_DIM);

        const char* levels[] = {"Легко", "Обычно", "Сложно", "Макс", "Без бота"};
        const float widths[] = {66, 74, 76, 60, 88};
        float x = PX;
        for (int i = 0; i < 5; i++) { Button(x, 66, widths[i], levels[i], A_LEVEL, i, level == i); x += widths[i] + 4; }

        DrawCoach();
        DrawMoves();
        DrawSummary();

        float w4 = (PW - 18) / 4, w2 = (PW - 6) / 2, x2 = PX + w2 + 6;
        int n = game.Count();
        Button(PX, 538, w4, "|<", A_FIRST, 0, false, view > 0);
        Button(PX + (w4 + 6), 538, w4, "<", A_PREV, 0, false, view > 0);
        Button(PX + (w4 + 6) * 2, 538, w4, ">", A_NEXT, 0, false, view < n);
        Button(PX + (w4 + 6) * 3, 538, w4, ">|", A_LAST, 0, false, view < n);
        Button(PX, 574, w2, "Подсказка (H)", A_HINT, 0, hint, HumanCanMove());
        Button(x2, 574, w2, Live() ? "Вернуть ход (Z)" : "Играть отсюда (Z)", A_BACK, 0, false, n > 0);
        Button(PX, 610, w2, "Новая партия (N)", A_NEW);
        Button(x2, 610, w2, Bot() ? "Сменить цвет (F)" : "Перевернуть (F)", A_SIDE);
        Button(PX, 646, w2, "Вставить PGN (Ctrl+V)", A_PASTE);
        Button(x2, 646, w2, "Копировать (Ctrl+C)", A_COPY, 0, false, n > 0);
    }

    void HandleKeys() {
        bool ctrl = IsKeyDown(KEY_LEFT_CONTROL) || IsKeyDown(KEY_RIGHT_CONTROL);
        auto pressed = [](int k) { return IsKeyPressed(k) || IsKeyPressedRepeat(k); };
        if (ctrl && IsKeyPressed(KEY_V)) action = A_PASTE;
        else if (ctrl && IsKeyPressed(KEY_C)) action = A_COPY;
        else if (pressed(KEY_LEFT)) action = A_PREV;
        else if (pressed(KEY_RIGHT)) action = A_NEXT;
        else if (IsKeyPressed(KEY_HOME)) action = A_FIRST;
        else if (IsKeyPressed(KEY_END)) action = A_LAST;
        else if (IsKeyPressed(KEY_H)) action = A_HINT;
        else if (IsKeyPressed(KEY_Z)) action = A_BACK;
        else if (IsKeyPressed(KEY_N)) action = A_NEW;
        else if (IsKeyPressed(KEY_F)) action = A_SIDE;
        for (int i = 0; i < 5; i++) if (IsKeyPressed(KEY_F1 + i)) { action = A_LEVEL; actionArg = i; }
    }

    void SetView(int v) {
        view = std::clamp(v, 0, game.Count());
        sel = promoFrom = -1;
        dragging = hint = false;
    }

    void RunAction() {
        switch (action) {
            case A_LEVEL: if (level != actionArg) { worker.Cancel(); jobId++; level = actionArg; sel = promoFrom = -1; } break;
            case A_FIRST: SetView(0); break;
            case A_PREV: SetView(view - 1); break;
            case A_NEXT: SetView(view + 1); break;
            case A_LAST: SetView(game.Count()); break;
            case A_GOTO: SetView(actionArg); break;
            case A_HINT:
                if (!HumanCanMove()) break;
                hint = !hint;
                break;
            case A_BACK: TakeBack(); break;
            case A_NEW: NewGame(); break;
            case A_SIDE: worker.Cancel(); jobId++; humanWhite = !humanWhite; sel = promoFrom = -1; hint = false; break;
            case A_PASTE: Paste(); break;
            case A_COPY: {
                if (!game.Count()) break;
                std::string me = "Player", bot = "Bot";
                SetClipboardText(ToPgn(game, !Bot() || humanWhite ? me : bot, !Bot() || !humanWhite ? me : bot).c_str());
                Toast("Партия скопирована в формате PGN");
                break;
            }
            default: break;
        }
        action = A_NONE;
    }

    void Frame() {
        float zoom = std::min(GetScreenWidth() / (float)VIEW_W, GetScreenHeight() / (float)VIEW_H);
        Camera2D cam = {};
        cam.zoom = zoom;
        cam.offset = {(GetScreenWidth() - VIEW_W * zoom) / 2, (GetScreenHeight() - VIEW_H * zoom) / 2};
        mouse = GetScreenToWorld2D(GetMousePosition(), cam);

        Update();
        HandleBoard();
        HandleKeys();

        BeginDrawing();
        ClearBackground(C_BG);
        BeginMode2D(cam);
        DrawEvalBar();
        DrawBoard();
        DrawPanel();
        if (GetTime() < toastUntil) {
            float w = TextW(toast, 18) + 32, x = BX + SQ * 4 - w / 2;
            DrawRectangleRounded({x, BY + SQ * 8 - 60, w, 38}, 0.4f, 6, Fade(BLACK, 0.85f));
            Text(toast, x + 16, BY + SQ * 8 - 50, 18, WHITE);
        }
        EndMode2D();
        EndDrawing();
        RunAction();
    }
};

int main() {
    SetTraceLogLevel(LOG_WARNING);
    SetConfigFlags(FLAG_WINDOW_RESIZABLE | FLAG_MSAA_4X_HINT | FLAG_VSYNC_HINT);
    InitWindow(VIEW_W, VIEW_H, "Chess Trainer");
    SetWindowMinSize(VIEW_W / 2, VIEW_H / 2);
    SetTargetFPS(60);
    SetExitKey(KEY_NULL); // Esc не закрывает окно случайно
    LoadAssets();
    {
        App app;
        while (!WindowShouldClose()) app.Frame();
    }
    CloseWindow();
    return 0;
}

// ================================================================
// 7. СПРАВОЧНИК ДЕБЮТОВ
// Ходы из открытой базы github.com/lichess-org/chess-openings (CC0), названия переведены.
// ================================================================

const char* const OPENING_NAMES[] = {
    "Английская защита",
    "Английское начало",
    "Английское начало: англо-голландская защита",
    "Английское начало: англо-грюнфельдовская защита",
    "Английское начало: англо-индийская защита",
    "Английское начало: англо-индийская защита, вариант Нимцовича",
    "Английское начало: англо-индийская защита, вариант Романишина",
    "Английское начало: англо-индийская защита, новоиндийское построение",
    "Английское начало: англо-индийская защита, система «Еж»",
    "Английское начало: англо-индийская защита, староиндийское построение",
    "Английское начало: англо-скандинавская защита",
    "Английское начало: атака Микенаса",
    "Английское начало: бременская система",
    "Английское начало: вариант с e6",
    "Английское начало: вариант с e6, защита Боголюбова",
    "Английское начало: вариант с e6, защита Кереса",
    "Английское начало: вариант с e6, защита Тарраша",
    "Английское начало: вариант с e6, отказанный неокаталон",
    "Английское начало: вариант с g6",
    "Английское начало: гамбит Яниша",
    "Английское начало: закрытый вариант, вариант Тайманова",
    "Английское начало: неокаталон",
    "Английское начало: обратная сицилианская",
    "Английское начало: обратная сицилианская, вариант Нимцовича",
    "Английское начало: обратная сицилианская, вариант Тайманова",
    "Английское начало: обратная сицилианская, вариант двух коней",
    "Английское начало: обратная сицилианская, вариант четырех коней",
    "Английское начало: обратная сицилианская, защита Кереса",
    "Английское начало: обратная сицилианская, защита Смыслова",
    "Английское начало: обратная сицилианская, обратная закрытая сицилианская",
    "Английское начало: обратная сицилианская, система Ботвинника",
    "Английское начало: отказанный неокаталон",
    "Английское начало: симметричный вариант",
    "Английское начало: симметричный вариант, вариант Рубинштейна",
    "Английское начало: симметричный вариант, вариант двух коней",
    "Английское начало: симметричный вариант, вариант с фианкетто",
    "Английское начало: симметричный вариант, вариант трех коней",
    "Английское начало: симметричный вариант, вариант четырех коней",
    "Английское начало: симметричный вариант, основной вариант",
    "Английское начало: симметричный вариант, система «Еж»",
    "Английское начало: симметричный вариант, система Ботвинника",
    "Английское начало: система Каро-Канн",
    "Английское начало: система четырех коней, вариант Нимцовича",
    "Английское начало: фланговый гамбит",
    "Атака «Амазонка»",
    "Атака «Бонгклауд»",
    "Атака Торре: вариант с фианкетто",
    "Атака Торре: классическая защита",
    "Атака Торре: классическая защита, вариант Нимцовича",
    "Атака Тромповского",
    "Атака Тромповского: вариант отравленной пешки",
    "Атака Тромповского: вариант с Bh4",
    "Атака Тромповского: классическая защита",
    "Венгерский дебют",
    "Венгерский дебют: симметричный вариант",
    "Венская партия",
    "Венская партия: вариант Мизеса",
    "Венская партия: вариант Паульсена",
    "Венская партия: вариант Стэнли",
    "Венская партия: вариант Стэнли, вариант Алехина",
    "Венская партия: вариант Стэнли, вариант Франкенштейна-Дракулы",
    "Венская партия: вариант Стэнли, вариант трех коней",
    "Венская партия: вариант Фалькбеера",
    "Венская партия: вариант Франкенштейна-Дракулы",
    "Венская партия: венский гамбит",
    "Венская партия: венский гамбит, атака Паульсена",
    "Венская партия: венский гамбит, вариант Брейера",
    "Венская партия: венский гамбит, вариант Стейница",
    "Венская партия: венский гамбит, главная линия",
    "Венская партия: венский гамбит, современный вариант",
    "Венская партия: гамбит Гампе-Муцио",
    "Венская партия: защита Макса Ланге",
    "Венская партия: контргамбит Филидора",
    "Венский гамбит",
    "Венский гамбит: гамбит Гампе-Альгайера",
    "Венский гамбит: гамбит Гампе-Альгайера, вариант Алапина",
    "Венский гамбит: гамбит Гампе-Муцио",
    "Венский гамбит: гамбит Стейница",
    "Венский гамбит: гамбит Стейница, главная линия",
    "Венский гамбит: защита Каннингема",
    "Волжский гамбит",
    "Волжский гамбит: атака «Нескафе фраппе»",
    "Волжский гамбит: вариант с фианкетто",
    "Волжский гамбит: система Зайцева",
    "Гамбит Блэкмара-Димера",
    "Гамбит Блэкмара-Димера: контргамбит Лембергера",
    "Гамбит Блюменфельда",
    "Гамбит Блюменфельда: вариант Шпильмана",
    "Гамбит Дураса",
    "Гамбит Энглунда",
    "Гамбит Энглунда: гамбит Хартлауба",
    "Гамбит Энглунда: главная линия",
    "Гамбит Энглунда: стокгольмский вариант",
    "Гамбит слона",
    "Голландская защита",
    "Голландская защита: атака Хоптона",
    "Голландская защита: вариант «Стоунволл»",
    "Голландская защита: вариант «Стоунволл», вариант Ботвинника",
    "Голландская защита: вариант «Стоунволл», вариант Чеховера",
    "Голландская защита: вариант «Стоунволл», современный вариант",
    "Голландская защита: вариант Алапина",
    "Голландская защита: вариант Алехина",
    "Голландская защита: вариант Рафаэля",
    "Голландская защита: вариант Рубинштейна",
    "Голландская защита: вариант с фианкетто",
    "Голландская защита: гамбит Стаунтона",
    "Голландская защита: гамбит Стаунтона, вариант Алехина",
    "Голландская защита: гамбит Стаунтона, вариант Ласкера",
    "Голландская защита: гамбит Стаунтона, вариант Нимцовича",
    "Голландская защита: гамбит Стаунтона, вариант Тартаковера",
    "Голландская защита: гамбит Стаунтона, вариант Чигорина",
    "Голландская защита: классический вариант",
    "Голландская защита: классический вариант, атака Блэкберна",
    "Голландская защита: классический вариант, система Ильина-Женевского",
    "Голландская защита: ленинградский вариант",
    "Голландская защита: основной вариант",
    "Голландская защита: принятый гамбит Стаунтона",
    "Дебют Амара",
    "Дебют Андерсена",
    "Дебют Барнса",
    "Дебют Берда",
    "Дебют Берда: вариант Ласкера",
    "Дебют Берда: гамбит Фрома",
    "Дебют Берда: гамбит Фрома, вариант Ласкера",
    "Дебют Берда: голландский вариант",
    "Дебют Ван Гета",
    "Дебют Ван Гета: атака Наполеона",
    "Дебют Вант-Крейса",
    "Дебют Вересова",
    "Дебют Гроба",
    "Дебют Гроба: гамбит Гроба",
    "Дебют Гроба: отказанный гамбит Гроба",
    "Дебют Дуркина",
    "Дебют Кадаша",
    "Дебют Клеменца",
    "Дебют Ларсена",
    "Дебют Ларсена: голландский вариант",
    "Дебют Ларсена: классический вариант",
    "Дебют Ларсена: симметричный вариант",
    "Дебют Ларсена: современный вариант",
    "Дебют Мизеса",
    "Дебют Нимцовича",
    "Дебют Нимцовича: вариант Брейера",
    "Дебют Нимцовича: вариант Кеннеди",
    "Дебют Нимцовича: вариант Кеннеди, атака Кереса",
    "Дебют Нимцовича: вариант Кеннеди, атака Паульсена",
    "Дебют Нимцовича: вариант Кеннеди, главная линия",
    "Дебют Нимцовича: вариант Микенаса",
    "Дебют Нимцовича: вариант Уильямса",
    "Дебют Нимцовича: скандинавский вариант",
    "Дебют Нимцовича: скандинавский вариант, вариант Боголюбова",
    "Дебют Нимцовича: скандинавский вариант, вариант с продвижением пешки",
    "Дебют Нимцовича: скандинавский вариант, разменный вариант",
    "Дебют Нимцовича: французский вариант",
    "Дебют Понциани",
    "Дебют Понциани: вариант Рети",
    "Дебют Понциани: вариант Романишина",
    "Дебют Понциани: вариант Стейница",
    "Дебют Понциани: испанский вариант",
    "Дебют Понциани: испанский вариант, атака Гаррвица",
    "Дебют Понциани: контратака Яниша",
    "Дебют Рети",
    "Дебют Рети: англо-славянский вариант",
    "Дебют Рети: англо-славянский вариант, вариант Боголюбова",
    "Дебют Рети: англо-славянский вариант, вариант Капабланки",
    "Дебют Рети: вариант с продвижением пешки",
    "Дебют Рети: гамбит Рети, вариант Кереса",
    "Дебют Рети: принятый гамбит Рети",
    "Дебют Рубинштейна",
    "Дебют Рубинштейна: защита Боголюбова",
    "Дебют Рубинштейна: классическая защита",
    "Дебют Сокольского",
    "Дебют Сокольского: балтийская защита",
    "Дебют Сокольского: симметричный вариант",
    "Дебют Сокольского: староиндийский вариант",
    "Дебют Сокольского: чешская защита",
    "Дебют Уэра",
    "Дебют Уэра: фланговый гамбит",
    "Дебют Цукерторта",
    "Дебют Цукерторта: гамбит Лисицына",
    "Дебют Цукерторта: гамбит Теннисона",
    "Дебют Цукерторта: голландский вариант",
    "Дебют королевских пешек",
    "Дебют королевских пешек: атака Наполеона",
    "Дебют королевских пешек: гамбит Филидора",
    "Дебют королевских пешек: защита Гундерама",
    "Дебют королевских пешек: защита Дамиано",
    "Дебют королевских пешек: ранний выход ферзя (2. Qh5)",
    "Дебют королевского коня",
    "Дебют королевского коня: основной вариант",
    "Дебют королевской пешки",
    "Дебют слона",
    "Дебют слона: берлинская защита",
    "Дебют слона: берлинская защита, гамбит Греко",
    "Дебют слона: венский вариант",
    "Дебют слона: гамбит Урусова",
    "Дебют трех коней",
    "Дебют трех коней: вариант Шлехтера",
    "Дебют трех коней: защита Стейница",
    "Дебют ферзевых пешек",
    "Дебют ферзевых пешек: атака «Стоунволл»",
    "Дебют ферзевых пешек: атака Барри",
    "Дебют ферзевых пешек: атака Барри, вариант Грюнфельда",
    "Дебют ферзевых пешек: атака Левитского",
    "Дебют ферзевых пешек: атака Торре",
    "Дебют ферзевых пешек: атака Торре, вариант Брейера",
    "Дебют ферзевых пешек: атака Торре, вариант Грюнфельда",
    "Дебют ферзевых пешек: вариант Цукерторта",
    "Дебют ферзевых пешек: вариант Чигорина",
    "Дебют ферзевых пешек: вариант Чигорина, вариант с фианкетто",
    "Дебют ферзевых пешек: дебют Вересова",
    "Дебют ферзевых пешек: дебют Вересова, классическая защита",
    "Дебют ферзевых пешек: лондонская система",
    "Дебют ферзевых пешек: симметричный вариант",
    "Дебют ферзевых пешек: система Колле",
    "Дебют ферзевых пешек: ускоренная лондонская система",
    "Дебют четырех коней",
    "Дебют четырех коней: гамбит «Хэллоуин»",
    "Дебют четырех коней: испанский вариант",
    "Дебют четырех коней: испанский вариант, вариант Нимцовича",
    "Дебют четырех коней: испанский вариант, вариант Рубинштейна",
    "Дебют четырех коней: испанский вариант, вариант Шпильмана",
    "Дебют четырех коней: испанский вариант, вариант Яновского",
    "Дебют четырех коней: испанский вариант, двойной испанский вариант",
    "Дебют четырех коней: испанский вариант, классический вариант",
    "Дебют четырех коней: испанский вариант, симметричный вариант",
    "Дебют четырех коней: итальянский вариант",
    "Дебют четырех коней: шотландский вариант",
    "Дебют четырех коней: шотландский вариант, белградский гамбит",
    "Дебют четырех коней: шотландский вариант, главная линия",
    "Дрезденский дебют",
    "Защита «Гиппопотам»",
    "Защита «Жареный лис»",
    "Защита «Кенгуру»",
    "Защита «Кенгуру»: защита Кереса",
    "Защита «Крыса»",
    "Защита «Лев»",
    "Защита «Лев»: штыковая атака",
    "Защита «Птеродактиль»",
    "Защита «Птеродактиль»: вариант с фианкетто",
    "Защита Алехина",
    "Защита Алехина: атака двух пешек",
    "Защита Алехина: атака двух пешек, вариант Ласкера",
    "Защита Алехина: атака двух пешек, вариант Микенаса",
    "Защита Алехина: атака четырех пешек",
    "Защита Алехина: атака четырех пешек, вариант Тартаковера",
    "Защита Алехина: атака четырех пешек, вариант с фианкетто",
    "Защита Алехина: атака четырех пешек, главная линия",
    "Защита Алехина: атака четырех пешек, система Ильина-Женевского",
    "Защита Алехина: бруклинский вариант",
    "Защита Алехина: вариант Кмоха",
    "Защита Алехина: вариант Мароци",
    "Защита Алехина: вариант погони",
    "Защита Алехина: основной вариант",
    "Защита Алехина: разменный вариант",
    "Защита Алехина: разменный вариант, вариант Карпова",
    "Защита Алехина: скандинавский вариант",
    "Защита Алехина: современный вариант",
    "Защита Алехина: современный вариант, вариант Алехина",
    "Защита Алехина: современный вариант, вариант Альбурта",
    "Защита Алехина: современный вариант, вариант Кереса",
    "Защита Алехина: современный вариант, вариант Ларсена",
    "Защита Алехина: современный вариант, главная линия",
    "Защита Барнса",
    "Защита Бенони",
    "Защита Бенони: атака четырех пешек",
    "Защита Бенони: атака четырех пешек, главная линия",
    "Защита Бенони: вариант Микенаса",
    "Защита Бенони: вариант Нимцовича",
    "Защита Бенони: вариант Тайманова",
    "Защита Бенони: вариант Ульмана",
    "Защита Бенони: вариант с e4",
    "Защита Бенони: вариант с фианкетто",
    "Защита Бенони: классический вариант",
    "Защита Бенони: классический вариант, главная линия",
    "Защита Бенони: система Громадки",
    "Защита Бенони: современный вариант",
    "Защита Бенони: старый Бенони",
    "Защита Бенони: чешский Бенони",
    "Защита Боголюбова",
    "Защита Боголюбова: вариант Витолиньша",
    "Защита Боголюбова: вариант Грюнфельда",
    "Защита Боголюбова: вариант Нимцовича",
    "Защита Боголюбова: вариант Уэйда-Смыслова",
    "Защита Боголюбова: вариант с отступлением",
    "Защита Боголюбова: разменный вариант",
    "Защита Борга",
    "Защита Голдсмита",
    "Защита Горвица",
    "Защита Грюнфельда",
    "Защита Грюнфельда: атака с Bf4",
    "Защита Грюнфельда: вариант Ботвинника",
    "Защита Грюнфельда: вариант Макогонова",
    "Защита Грюнфельда: вариант Опоченского",
    "Защита Грюнфельда: вариант с Nf3",
    "Защита Грюнфельда: вариант с Nf3, венгерский вариант",
    "Защита Грюнфельда: вариант с Nf3, венский вариант",
    "Защита Грюнфельда: вариант с фианкетто",
    "Защита Грюнфельда: защита Смыслова",
    "Защита Грюнфельда: разменный вариант",
    "Защита Грюнфельда: разменный вариант, вариант Ларсена",
    "Защита Грюнфельда: разменный вариант, вариант Спасского",
    "Защита Грюнфельда: разменный вариант, классический вариант",
    "Защита Грюнфельда: русская система",
    "Защита Грюнфельда: русская система, вариант Бирна",
    "Защита Грюнфельда: русская система, вариант Кереса",
    "Защита Грюнфельда: русская система, вариант Левенфиша",
    "Защита Грюнфельда: русская система, вариант Принса",
    "Защита Грюнфельда: русская система, вариант Смыслова",
    "Защита Грюнфельда: русская система, венгерский вариант",
    "Защита Грюнфельда: русская система, югославский вариант",
    "Защита Грюнфельда: стокгольмский вариант",
    "Защита Гундерама",
    "Защита Дёри",
    "Защита Каро-Канн",
    "Защита Каро-Канн: атака Панова",
    "Защита Каро-Канн: атака Панова, вариант с фианкетто",
    "Защита Каро-Канн: атака Панова, главная линия",
    "Защита Каро-Канн: вариант Брейера",
    "Защита Каро-Канн: вариант Бронштейна-Ларсена",
    "Защита Каро-Канн: вариант Карпова",
    "Защита Каро-Канн: вариант Карпова, вариант Смыслова",
    "Защита Каро-Канн: вариант Карпова, современный вариант",
    "Защита Каро-Канн: вариант Мароци",
    "Защита Каро-Канн: вариант Тартаковера",
    "Защита Каро-Канн: вариант двух коней",
    "Защита Каро-Канн: вариант с продвижением пешки",
    "Защита Каро-Канн: вариант с продвижением пешки, вариант Ботвинника-Карлса",
    "Защита Каро-Канн: вариант с продвижением пешки, вариант Таля",
    "Защита Каро-Канн: вариант с продвижением пешки, вариант Шорта",
    "Защита Каро-Канн: вариант с продвижением пешки, штыковая атака",
    "Защита Каро-Канн: главная линия",
    "Защита Каро-Канн: классический вариант",
    "Защита Каро-Канн: классический вариант, вариант Сейравана",
    "Защита Каро-Канн: классический вариант, вариант Спасского",
    "Защита Каро-Канн: классический вариант, главная линия",
    "Защита Каро-Канн: разменный вариант",
    "Защита Каро-Канн: разменный вариант, вариант Рубинштейна",
    "Защита Каро-Канн: современный вариант",
    "Защита Каро-Канн: ускоренная атака Панова",
    "Защита Каро-Канн: ускоренная атака Панова, современный вариант",
    "Защита Карра",
    "Защита Микенаса",
    "Защита Нимцовича",
    "Защита Нимцовича: вариант Земиша",
    "Защита Нимцовича: вариант Земиша, вариант Ботвинника",
    "Защита Нимцовича: вариант Земиша, вариант Капабланки",
    "Защита Нимцовича: вариант Земиша, вариант Кереса",
    "Защита Нимцовича: вариант Земиша, вариант О'Келли",
    "Защита Нимцовича: вариант Кмоха",
    "Защита Нимцовича: вариант Решевского",
    "Защита Нимцовича: вариант Романишина",
    "Защита Нимцовича: вариант Симагина",
    "Защита Нимцовича: вариант Шпильмана",
    "Защита Нимцовича: вариант трех коней",
    "Защита Нимцовича: защита Рагозина",
    "Защита Нимцовича: классический вариант",
    "Защита Нимцовича: классический вариант, берлинский вариант",
    "Защита Нимцовича: классический вариант, вариант Ноа",
    "Защита Нимцовича: классический вариант, защита Кереса",
    "Защита Нимцовича: классический вариант, современный вариант",
    "Защита Нимцовича: классический вариант, цюрихский вариант",
    "Защита Нимцовича: ленинградский вариант",
    "Защита Нимцовича: основной вариант",
    "Защита Нимцовича: основной вариант, классическая защита",
    "Защита Нимцовича: основной вариант, система Ботвинника",
    "Защита Нимцовича: петербургский вариант",
    "Защита Нимцовича: петербургский вариант, вариант Фишера",
    "Защита Нимцовича: система Рубинштейна",
    "Защита Нимцовича: система Рубинштейна, вариант Рубинштейна",
    "Защита Нимцовича: система Рубинштейна, вариант Тайманова",
    "Защита Нимцовича: система Рубинштейна, вариант Хюбнера",
    "Защита Оуэна",
    "Защита Пирца-Уфимцева",
    "Защита Пирца-Уфимцева: австрийская атака",
    "Защита Пирца-Уфимцева: атака 150",
    "Защита Пирца-Уфимцева: вариант Бирна",
    "Защита Пирца-Уфимцева: классический вариант",
    "Защита Пирца-Уфимцева: классический вариант, вариант Шлехтера",
    "Защита Пирца-Уфимцева: штыковая атака",
    "Защита Святого Георгия",
    "Защита Тарраша",
    "Защита Тарраша: вариант двух коней",
    "Защита Тарраша: гамбит Маршалла",
    "Защита Тарраша: классический вариант",
    "Защита Тарраша: классический вариант, вариант Боголюбова",
    "Защита Тарраша: классический вариант, вариант Рети",
    "Защита Тарраша: классический вариант, вариант Спасского",
    "Защита Тарраша: классический вариант, вариант с продвижением пешки",
    "Защита Тарраша: классический вариант, главная линия",
    "Защита Тарраша: симметричный вариант",
    "Защита Тарраша: система Рубинштейна",
    "Защита Уэйда",
    "Защита Уэра",
    "Защита Филидора",
    "Защита Филидора: атака Паульсена",
    "Защита Филидора: вариант «Лев»",
    "Защита Филидора: вариант Ларсена",
    "Защита Филидора: вариант Нимцовича",
    "Защита Филидора: вариант Стейница",
    "Защита Филидора: вариант Ханхэма",
    "Защита Филидора: вариант Ханхэма, вариант Шлехтера",
    "Защита Филидора: гамбит Морфи",
    "Защита Филидора: гамбит Филидора",
    "Защита Филидора: контргамбит Лопеса",
    "Защита Филидора: контргамбит Филидора",
    "Защита Филидора: контргамбит Филидора, вариант Цукерторта",
    "Защита Филидора: разменный вариант",
    "Защита Цукерторта",
    "Индийская защита",
    "Индийская защита: атака Тартаковера",
    "Индийская защита: будапештский гамбит",
    "Индийская защита: будапештский гамбит, главная линия",
    "Индийская защита: лондонская система",
    "Индийская защита: основной вариант",
    "Индийская защита: система Колле, староиндийский вариант",
    "Индийская защита: ускоренная лондонская система",
    "Ирландский гамбит",
    "Испанская партия",
    "Испанская партия: атака Маршалла",
    "Испанская партия: атака Маршалла, главная линия",
    "Испанская партия: атака Маршалла, современный вариант",
    "Испанская партия: берлинская защита",
    "Испанская партия: берлинская защита, берлинская стена",
    "Испанская партия: берлинская защита, вариант Рио-де-Жанейро",
    "Испанская партия: берлинская защита, вариант Цукерторта",
    "Испанская партия: берлинская защита, вариант Эрме",
    "Испанская партия: вариант с отступлением",
    "Испанская партия: вариант с фианкетто",
    "Испанская партия: гамбит Яниша",
    "Испанская партия: гамбит Яниша, вариант Тартаковера",
    "Испанская партия: гамбит Яниша, классическая защита (3... Bc5)",
    "Испанская партия: гамбит Яниша, разменный вариант",
    "Испанская партия: закрытый вариант",
    "Испанская партия: закрытый вариант, атака Уоррелла",
    "Испанская партия: закрытый вариант, атака в центре",
    "Испанская партия: закрытый вариант, вариант Авербаха",
    "Испанская партия: закрытый вариант, вариант Боголюбова",
    "Испанская партия: закрытый вариант, вариант Карпова",
    "Испанская партия: закрытый вариант, защита Брейера",
    "Испанская партия: закрытый вариант, защита Кереса",
    "Испанская партия: закрытый вариант, защита Смыслова",
    "Испанская партия: закрытый вариант, защита Чигорина",
    "Испанская партия: закрытый вариант, отложенный размен",
    "Испанская партия: закрытый вариант, система Зайцева",
    "Испанская партия: закрытый вариант, система Флора-Зайцева",
    "Испанская партия: защита Берда",
    "Испанская партия: защита Берда, вариант Паульсена",
    "Испанская партия: защита Коцио",
    "Испанская партия: защита Коцио, вариант Паульсена",
    "Испанская партия: защита Морфи",
    "Испанская партия: защита Морфи, архангельский вариант",
    "Испанская партия: защита Морфи, вариант Андерсена",
    "Испанская партия: защита Морфи, вариант Маккензи",
    "Испанская партия: защита Морфи, вариант Тарраша",
    "Испанская партия: защита Морфи, вариант Тартаковера",
    "Испанская партия: защита Морфи, вариант с фианкетто",
    "Испанская партия: защита Морфи, защита Коцио",
    "Испанская партия: защита Морфи, новоархангельский вариант",
    "Испанская партия: защита Морфи, норвежский вариант",
    "Испанская партия: защита Морфи, отложенная классическая защита",
    "Испанская партия: защита Морфи, улучшенная защита Стейница",
    "Испанская партия: защита Стейница",
    "Испанская партия: защита Стейница, атака Нимцовича",
    "Испанская партия: классическая защита (3... Bc5)",
    "Испанская партия: классическая защита (3... Bc5), вариант Харузека",
    "Испанская партия: классическая защита (3... Bc5), центральный вариант",
    "Испанская партия: открытый вариант",
    "Испанская партия: открытый вариант, атака Хоуэлла",
    "Испанская партия: открытый вариант, берлинский вариант",
    "Испанская партия: открытый вариант, вариант Бернштейна",
    "Испанская партия: открытый вариант, вариант Дилворта",
    "Испанская партия: открытый вариант, вариант Цукерторта",
    "Испанская партия: открытый вариант, гамбит Карпова",
    "Испанская партия: открытый вариант, главная линия",
    "Испанская партия: открытый вариант, итальянский вариант",
    "Испанская партия: открытый вариант, классическая защита",
    "Испанская партия: открытый вариант, петербургский вариант",
    "Испанская партия: открытый вариант, рижский вариант",
    "Испанская партия: разменный вариант",
    "Испанская партия: разменный вариант, вариант Алехина",
    "Испанская партия: разменный вариант, вариант Кереса",
    "Испанская партия: разменный вариант, основной вариант",
    "Испанская партия: улучшенная защита Стейница",
    "Испанская партия: улучшенная защита Стейница, вариант Болеславского",
    "Итальянская партия",
    "Итальянская партия: венгерская защита",
    "Итальянская партия: венгерская защита, вариант Тартаковера",
    "Итальянская партия: гамбит Блэкберна",
    "Итальянская партия: гамбит Дейца",
    "Итальянская партия: гамбит Розентретера",
    "Итальянская партия: гамбит Эванса",
    "Итальянская партия: гамбит Эванса, атака Тартаковера",
    "Итальянская партия: гамбит Эванса, вариант Андерсена",
    "Итальянская партия: гамбит Эванса, вариант Левенфиша",
    "Итальянская партия: гамбит Эванса, вариант Паульсена",
    "Итальянская партия: гамбит Эванса, вариант Стейница",
    "Итальянская партия: гамбит Эванса, вариант Ульвестада",
    "Итальянская партия: гамбит Эванса, главная линия",
    "Итальянская партия: гамбит Эванса, защита Ласкера",
    "Итальянская партия: джуоко пьяниссимо",
    "Итальянская партия: джуоко пьяно",
    "Итальянская партия: джуоко пьяно, вариант Бернштейна",
    "Итальянская партия: джуоко пьяно, вариант Стейница",
    "Итальянская партия: защита двух коней",
    "Итальянская партия: защита двух коней, атака 4. Ng5",
    "Итальянская партия: защита двух коней, атака Макса Ланге",
    "Итальянская партия: защита двух коней, атака Фегателло",
    "Итальянская партия: защита двух коней, вариант Мароци",
    "Итальянская партия: защита двух коней, вариант Стейница",
    "Итальянская партия: защита двух коней, вариант Ульвестада",
    "Итальянская партия: защита двух коней, вариант Фрица",
    "Итальянская партия: защита двух коней, защита Полерио",
    "Итальянская партия: защита двух коней, контратака Тракслера",
    "Итальянская партия: классический вариант",
    "Итальянская партия: классический вариант, атака в центре",
    "Итальянская партия: классический вариант, вариант Тарраша",
    "Итальянская партия: классический вариант, гамбит Греко",
    "Итальянская партия: классический вариант, джуоко пьяниссимо",
    "Итальянская партия: классический вариант, закрытый вариант",
    "Итальянская партия: отказанный гамбит Эванса",
    "Итальянская партия: отказанный гамбит Эванса, вариант Шоуолтера",
    "Итальянская партия: принятый гамбит Эванса",
    "Итальянская партия: шотландский гамбит",
    "Итальянская партия: шотландский гамбит, атака Макса Ланге",
    "Каталонское начало",
    "Каталонское начало: закрытый вариант",
    "Каталонское начало: закрытый вариант, вариант Ботвинника",
    "Каталонское начало: закрытый вариант, главная линия",
    "Каталонское начало: защита Тарраша",
    "Каталонское начало: открытый вариант",
    "Каталонское начало: открытый вариант, вариант Алехина",
    "Королевский гамбит",
    "Латышский гамбит",
    "Лондонская система",
    "Лондонская система: вариант отравленной пешки",
    "Мариенбадская система",
    "Мексиканская защита",
    "Неогрюнфельд",
    "Неогрюнфельд: вариант Гоглидзе",
    "Неогрюнфельд: классический вариант",
    "Неогрюнфельд: отложенный размен",
    "Неогрюнфельд: разменный вариант",
    "Новоиндийская защита",
    "Новоиндийская защита: вариант Авербаха",
    "Новоиндийская защита: вариант Капабланки",
    "Новоиндийская защита: вариант Каспарова",
    "Новоиндийская защита: вариант Каспарова-Петросяна",
    "Новоиндийская защита: вариант Каспарова-Петросяна, главная линия",
    "Новоиндийская защита: вариант Каспарова-Петросяна, классический вариант",
    "Новоиндийская защита: вариант Каспарова-Петросяна, современный вариант",
    "Новоиндийская защита: вариант Опоченского",
    "Новоиндийская защита: вариант Петросяна",
    "Новоиндийская защита: вариант с фианкетто",
    "Новоиндийская защита: вариант с фианкетто, вариант Земиша",
    "Новоиндийская защита: вариант с фианкетто, вариант Нимцовича",
    "Новоиндийская защита: вариант с фианкетто, вариант Рубинштейна",
    "Новоиндийская защита: классический вариант",
    "Новоиндийская защита: система Спасского",
    "Отказанный волжский гамбит",
    "Отказанный волжский гамбит: атака слона",
    "Отказанный волжский гамбит: главная линия",
    "Отказанный гамбит Блэкмара-Димера",
    "Отказанный гамбит Энглунда",
    "Отказанный королевский гамбит",
    "Отказанный королевский гамбит: классический вариант",
    "Отказанный королевский гамбит: классический вариант, вариант Рети",
    "Отказанный королевский гамбит: классический вариант, вариант Ханхэма",
    "Отказанный королевский гамбит: контргамбит Фалькбеера",
    "Отказанный королевский гамбит: контргамбит Фалькбеера, атака Блэкберна",
    "Отказанный королевский гамбит: контргамбит Фалькбеера, вариант Алапина",
    "Отказанный королевский гамбит: контргамбит Фалькбеера, вариант Рубинштейна",
    "Отказанный королевский гамбит: контргамбит Фалькбеера, вариант Тарраша",
    "Отказанный королевский гамбит: контргамбит Фалькбеера, вариант Харузека",
    "Отказанный королевский гамбит: принятый контргамбит Фалькбеера",
    "Отказанный северный гамбит",
    "Отказанный ферзевый гамбит",
    "Отказанный ферзевый гамбит: австрийская атака",
    "Отказанный ферзевый гамбит: австрийская защита",
    "Отказанный ферзевый гамбит: атака Гаррвица",
    "Отказанный ферзевый гамбит: атака Гаррвица, вариант с фианкетто",
    "Отказанный ферзевый гамбит: атака Гаррвица, главная линия",
    "Отказанный ферзевый гамбит: атака Гаррвица, защита двух коней",
    "Отказанный ферзевый гамбит: атака Гаррвица, ортодоксальная защита",
    "Отказанный ферзевый гамбит: балтийская защита",
    "Отказанный ферзевый гамбит: вариант «Стоунволл»",
    "Отказанный ферзевый гамбит: вариант Алапина",
    "Отказанный ферзевый гамбит: вариант Алаторцева",
    "Отказанный ферзевый гамбит: вариант Алехина",
    "Отказанный ферзевый гамбит: вариант Капабланки",
    "Отказанный ферзевый гамбит: вариант Ульмана",
    "Отказанный ферзевый гамбит: вариант Шпильмана",
    "Отказанный ферзевый гамбит: вариант Яновского",
    "Отказанный ферзевый гамбит: вариант трех коней",
    "Отказанный ферзевый гамбит: венский вариант",
    "Отказанный ферзевый гамбит: венский вариант, спокойный вариант",
    "Отказанный ферзевый гамбит: защита Ласкера",
    "Отказанный ферзевый гамбит: защита Ласкера, вариант Бернштейна",
    "Отказанный ферзевый гамбит: защита Ласкера, главная линия",
    "Отказанный ферзевый гамбит: защита Ласкера, русская система",
    "Отказанный ферзевый гамбит: защита Маршалла",
    "Отказанный ферзевый гамбит: защита Рагозина",
    "Отказанный ферзевый гамбит: защита Рагозина, вариант Алехина",
    "Отказанный ферзевый гамбит: защита Рагозина, венский вариант",
    "Отказанный ферзевый гамбит: защита Тарраша",
    "Отказанный ферзевый гамбит: защита Тарраша, вариант Штольца",
    "Отказанный ферзевый гамбит: защита Тартаковера",
    "Отказанный ферзевый гамбит: защита Тартаковера, разменный вариант",
    "Отказанный ферзевый гамбит: защита Чигорина",
    "Отказанный ферзевый гамбит: защита Чигорина, вариант Яновского",
    "Отказанный ферзевый гамбит: защита Чигорина, главная линия",
    "Отказанный ферзевый гамбит: защита Чигорина, разменный вариант",
    "Отказанный ферзевый гамбит: кембридж-спрингский вариант",
    "Отказанный ферзевый гамбит: кембридж-спрингский вариант, вариант Боголюбова",
    "Отказанный ферзевый гамбит: кембридж-спрингский вариант, вариант Капабланки",
    "Отказанный ферзевый гамбит: кембридж-спрингский вариант, вариант Рубинштейна",
    "Отказанный ферзевый гамбит: кембридж-спрингский вариант, югославский вариант",
    "Отказанный ферзевый гамбит: контргамбит Альбина",
    "Отказанный ферзевый гамбит: контргамбит Альбина, вариант Спасского",
    "Отказанный ферзевый гамбит: контргамбит Альбина, вариант Яновского",
    "Отказанный ферзевый гамбит: контргамбит Альбина, вариант с фианкетто",
    "Отказанный ферзевый гамбит: контргамбит Альбина, защита Тартаковера",
    "Отказанный ферзевый гамбит: контргамбит Альбина, современный вариант",
    "Отказанный ферзевый гамбит: манхэттенский вариант",
    "Отказанный ферзевый гамбит: неоортодоксальный вариант",
    "Отказанный ферзевый гамбит: неоортодоксальный вариант, главная линия",
    "Отказанный ферзевый гамбит: ортодоксальная защита",
    "Отказанный ферзевый гамбит: ортодоксальная защита, атака Рубинштейна",
    "Отказанный ферзевый гамбит: ортодоксальная защита, вариант Алехина",
    "Отказанный ферзевый гамбит: ортодоксальная защита, вариант Ботвинника",
    "Отказанный ферзевый гамбит: ортодоксальная защита, вариант Капабланки",
    "Отказанный ферзевый гамбит: ортодоксальная защита, вариант Рубинштейна",
    "Отказанный ферзевый гамбит: ортодоксальная защита, вариант Хеннебергера",
    "Отказанный ферзевый гамбит: ортодоксальная защита, вариант Яновского",
    "Отказанный ферзевый гамбит: ортодоксальная защита, вариант с фианкетто",
    "Отказанный ферзевый гамбит: ортодоксальная защита, главная линия",
    "Отказанный ферзевый гамбит: ортодоксальная защита, классический вариант",
    "Отказанный ферзевый гамбит: полузащита Тарраша",
    "Отказанный ферзевый гамбит: полузащита Тарраша, вариант Кмоха",
    "Отказанный ферзевый гамбит: полузащита Тарраша, вариант Левенфиша",
    "Отказанный ферзевый гамбит: полузащита Тарраша, главная линия",
    "Отказанный ферзевый гамбит: полузащита Тарраша, разменный вариант",
    "Отказанный ферзевый гамбит: полузащита Тарраша, симметричный вариант",
    "Отказанный ферзевый гамбит: полуславянский вариант",
    "Отказанный ферзевый гамбит: разменный вариант",
    "Отказанный ферзевый гамбит: разменный вариант, вариант Земиша",
    "Отказанный ферзевый гамбит: разменный вариант, вариант Решевского",
    "Отказанный ферзевый гамбит: разменный вариант, вариант Чебаненко",
    "Отказанный ферзевый гамбит: разменный вариант, позиционный вариант",
    "Отказанный ферзевый гамбит: современный вариант",
    "Полуславянская защита",
    "Полуславянская защита: антимосковский гамбит",
    "Полуславянская защита: вариант Боголюбова",
    "Полуславянская защита: вариант Ботвинника",
    "Полуславянская защита: вариант Нотебоома",
    "Полуславянская защита: вариант Штольца",
    "Полуславянская защита: гамбит Маршалла",
    "Полуславянская защита: гамбит Маршалла, главная линия",
    "Полуславянская защита: главная линия",
    "Полуславянская защита: защита Чигорина",
    "Полуславянская защита: меранский вариант",
    "Полуславянская защита: меранский вариант, вариант Блюменфельда",
    "Полуславянская защита: меранский вариант, старый вариант",
    "Полуславянская защита: московский вариант",
    "Полуславянская защита: основной вариант",
    "Полуславянская защита: система Рубинштейна",
    "Полуславянская защита: спокойный вариант",
    "Польская защита",
    "Португальский дебют",
    "Португальский дебют: португальский гамбит",
    "Принятый волжский гамбит",
    "Принятый волжский гамбит: вариант с прогулкой короля",
    "Принятый волжский гамбит: вариант с фианкетто",
    "Принятый волжский гамбит: вариант со взятием на a6",
    "Принятый волжский гамбит: современный вариант",
    "Принятый гамбит Блэкмара-Димера",
    "Принятый гамбит Блэкмара-Димера: гамбит Райдера",
    "Принятый гамбит Блэкмара-Димера: защита Боголюбова",
    "Принятый гамбит Блэкмара-Димера: защита Боголюбова, атака Нимцовича",
    "Принятый гамбит Блэкмара-Димера: защита Гундерама",
    "Принятый гамбит Блэкмара-Димера: защита Тейхмана",
    "Принятый гамбит Блэкмара-Димера: защита Тейхмана, классический вариант",
    "Принятый гамбит Блэкмара-Димера: защита Циглера",
    "Принятый гамбит Блэкмара-Димера: защита Эйве",
    "Принятый гамбит Блюменфельда",
    "Принятый королевский гамбит",
    "Принятый королевский гамбит: гамбит Альгайера",
    "Принятый королевский гамбит: гамбит Ганштейна",
    "Принятый королевский гамбит: гамбит Греко",
    "Принятый королевский гамбит: гамбит Кизерицкого",
    "Принятый королевский гамбит: гамбит Кизерицкого, берлинская защита",
    "Принятый королевский гамбит: гамбит Кизерицкого, защита Полерио",
    "Принятый королевский гамбит: гамбит Муцио",
    "Принятый королевский гамбит: гамбит Розентретера",
    "Принятый королевский гамбит: гамбит Сальвио",
    "Принятый королевский гамбит: гамбит Сальвио, гамбит Кохрейна",
    "Принятый королевский гамбит: гамбит Сальвио, контратака Андерсена",
    "Принятый королевский гамбит: гамбит Филидора",
    "Принятый королевский гамбит: гамбит королевского коня",
    "Принятый королевский гамбит: гамбит слона",
    "Принятый королевский гамбит: гамбит слона, атака Мак-Доннелла",
    "Принятый королевский гамбит: гамбит слона, атака Паульсена",
    "Принятый королевский гамбит: гамбит слона, вариант Андерсена",
    "Принятый королевский гамбит: гамбит слона, вариант Боголюбова",
    "Принятый королевский гамбит: гамбит слона, гамбит Кизерицкого",
    "Принятый королевский гамбит: гамбит слона, защита Боголюбова",
    "Принятый королевский гамбит: гамбит слона, защита Коцио",
    "Принятый королевский гамбит: гамбит слона, защита Стейница",
    "Принятый королевский гамбит: гамбит слона, классическая защита",
    "Принятый королевский гамбит: двойной гамбит Муцио",
    "Принятый королевский гамбит: защита Аббации",
    "Принятый королевский гамбит: защита Аббации, главная линия",
    "Принятый королевский гамбит: защита Беккера",
    "Принятый королевский гамбит: защита Каннингема",
    "Принятый королевский гамбит: защита Фишера",
    "Принятый королевский гамбит: защита Фишера, испанский вариант",
    "Принятый королевский гамбит: защита Шаллопа",
    "Принятый латышский гамбит",
    "Принятый латышский гамбит: атака Нимцовича",
    "Принятый латышский гамбит: главная линия",
    "Принятый северный гамбит",
    "Принятый северный гамбит: защита Чигорина",
    "Принятый северный гамбит: классическая защита",
    "Принятый ферзевый гамбит",
    "Принятый ферзевый гамбит: вариант Смыслова",
    "Принятый ферзевый гамбит: вариант Фурмана",
    "Принятый ферзевый гамбит: вариант Шоуолтера",
    "Принятый ферзевый гамбит: защита Алехина",
    "Принятый ферзевый гамбит: защита Боголюбова",
    "Принятый ферзевый гамбит: классическая защита",
    "Принятый ферзевый гамбит: классическая защита, вариант Рубинштейна",
    "Принятый ферзевый гамбит: классическая защита, вариант Стейница",
    "Принятый ферзевый гамбит: классическая защита, главная линия",
    "Принятый ферзевый гамбит: классическая защита, система Алехина",
    "Принятый ферзевый гамбит: классический вариант",
    "Принятый ферзевый гамбит: классический вариант, вариант Фурмана",
    "Принятый ферзевый гамбит: маннгеймский вариант",
    "Принятый ферзевый гамбит: основной вариант",
    "Принятый ферзевый гамбит: старый вариант",
    "Принятый ферзевый гамбит: центральный вариант",
    "Принятый ферзевый гамбит: центральный вариант, система Алехина",
    "Русская партия",
    "Русская партия: атака Нимцовича",
    "Русская партия: атака Паульсена",
    "Русская партия: вариант Дамиано",
    "Русская партия: гамбит Кохрейна",
    "Русская партия: гамбит Стаффорда",
    "Русская партия: дебют трех коней",
    "Русская партия: итальянский вариант",
    "Русская партия: классическая атака",
    "Русская партия: классическая атака, вариант Мароци",
    "Русская партия: классическая атака, вариант Тарраша",
    "Русская партия: классическая атака, вариант Чигорина",
    "Русская партия: классическая атака, закрытый вариант",
    "Русская партия: принятый гамбит Стаффорда",
    "Русская партия: современная атака",
    "Русская партия: современная атака, атака в центре",
    "Русская партия: современная атака, вариант Стейница",
    "Русская партия: современная атака, симметричный вариант",
    "Сарагосский дебют",
    "Северный гамбит",
    "Система Колле",
    "Система Раппорта-Джобавы",
    "Система Юсупова-Рубинштейна",
    "Сицилианская защита",
    "Сицилианская защита: атака Боудлера",
    "Сицилианская защита: атака Гран-при",
    "Сицилианская защита: атака Мак-Доннелла",
    "Сицилианская защита: атака Рихтера-Раузера",
    "Сицилианская защита: атака Рихтера-Раузера, вариант Витолиньша",
    "Сицилианская защита: атака Рихтера-Раузера, вариант дракона",
    "Сицилианская защита: атака Рихтера-Раузера, классический вариант",
    "Сицилианская защита: атака Рихтера-Раузера, разменный вариант",
    "Сицилианская защита: атака Рихтера-Раузера, современный вариант",
    "Сицилианская защита: атака Россолимо",
    "Сицилианская защита: атака Россолимо, вариант с фианкетто",
    "Сицилианская защита: атака Созина",
    "Сицилианская защита: атака Созина, вариант Фишера",
    "Сицилианская защита: атака Созина, главная линия",
    "Сицилианская защита: вариант Алапина",
    "Сицилианская защита: вариант Болеславского",
    "Сицилианская защита: вариант Калашникова",
    "Сицилианская защита: вариант Кана",
    "Сицилианская защита: вариант Кана, вариант Полугаевского",
    "Сицилианская защита: вариант Кана, система Мароци",
    "Сицилианская защита: вариант Кана, современный вариант",
    "Сицилианская защита: вариант Кереса",
    "Сицилианская защита: вариант Левенталя",
    "Сицилианская защита: вариант Найдорфа",
    "Сицилианская защита: вариант Найдорфа, амстердамский вариант",
    "Сицилианская защита: вариант Найдорфа, английская атака",
    "Сицилианская защита: вариант Найдорфа, атака Липницкого",
    "Сицилианская защита: вариант Найдорфа, вариант Опоченского",
    "Сицилианская защита: вариант Найдорфа, вариант Полугаевского",
    "Сицилианская защита: вариант Найдорфа, вариант отравленной пешки",
    "Сицилианская защита: вариант Найдорфа, главная линия",
    "Сицилианская защита: вариант Найдорфа, схевенингенский вариант",
    "Сицилианская защита: вариант Нимцовича",
    "Сицилианская защита: вариант Нимцовича, вариант с продвижением пешки",
    "Сицилианская защита: вариант Нимцовича, главная линия",
    "Сицилианская защита: вариант Нимцовича, закрытый вариант",
    "Сицилианская защита: вариант Нимцовича, разменный вариант",
    "Сицилианская защита: вариант О'Келли",
    "Сицилианская защита: вариант О'Келли, система Мароци",
    "Сицилианская защита: вариант О'Келли, фланговый гамбит",
    "Сицилианская защита: вариант Принса",
    "Сицилианская защита: вариант Свешникова (Ласкера-Пеликана)",
    "Сицилианская защита: вариант Свешникова (Ласкера-Пеликана), вариант Шлехтера",
    "Сицилианская защита: вариант Свешникова (Ласкера-Пеликана), вариант с отступлением",
    "Сицилианская защита: вариант Свешникова (Ласкера-Пеликана), защита Берда",
    "Сицилианская защита: вариант Свешникова (Ласкера-Пеликана), разменный вариант",
    "Сицилианская защита: вариант Свешникова (Ласкера-Пеликана), челябинский вариант",
    "Сицилианская защита: вариант Стаунтона-Кохрейна",
    "Сицилианская защита: вариант Тайманова",
    "Сицилианская защита: вариант Тайманова, вариант Бастрикова",
    "Сицилианская защита: вариант Тайманова, современный вариант",
    "Сицилианская защита: вариант Чеховера",
    "Сицилианская защита: вариант Чеховера, система Зайцева",
    "Сицилианская защита: вариант Шпильмана",
    "Сицилианская защита: вариант дракона",
    "Сицилианская защита: вариант дракона, вариант Левенфиша",
    "Сицилианская защита: вариант дракона, вариант с фианкетто",
    "Сицилианская защита: вариант дракона, классический вариант",
    "Сицилианская защита: вариант дракона, ускоренный дракон",
    "Сицилианская защита: вариант дракона, югославская атака",
    "Сицилианская защита: вариант со связкой",
    "Сицилианская защита: вариант четырех коней",
    "Сицилианская защита: вариант четырех коней, разменный вариант",
    "Сицилианская защита: гамбит Морра",
    "Сицилианская защита: гамбит Морфи",
    "Сицилианская защита: закрытый вариант",
    "Сицилианская защита: закрытый вариант, вариант Смыслова",
    "Сицилианская защита: закрытый вариант, вариант Чебаненко",
    "Сицилианская защита: закрытый вариант, вариант с фианкетто",
    "Сицилианская защита: классический вариант",
    "Сицилианская защита: классический вариант, атака Созина",
    "Сицилианская защита: классический вариант, вариант с фианкетто",
    "Сицилианская защита: московский вариант",
    "Сицилианская защита: московский вариант, главная линия",
    "Сицилианская защита: отказанный гамбит Морра",
    "Сицилианская защита: открытый вариант",
    "Сицилианская защита: отложенный вариант Алапина",
    "Сицилианская защита: принятый гамбит Морра",
    "Сицилианская защита: принятый гамбит Морра, вариант с фианкетто",
    "Сицилианская защита: принятый гамбит Морра, защита Морфи",
    "Сицилианская защита: сверхускоренный дракон",
    "Сицилианская защита: современный вариант",
    "Сицилианская защита: современный вариант, главная линия",
    "Сицилианская защита: схевенингенский вариант",
    "Сицилианская защита: схевенингенский вариант, английская атака",
    "Сицилианская защита: схевенингенский вариант, атака Кереса",
    "Сицилианская защита: схевенингенский вариант, вариант Витолиньша",
    "Сицилианская защита: схевенингенский вариант, вариант Таля",
    "Сицилианская защита: схевенингенский вариант, вариант с фианкетто",
    "Сицилианская защита: схевенингенский вариант, классический вариант",
    "Сицилианская защита: схевенингенский вариант, современный вариант",
    "Сицилианская защита: ускоренный дракон",
    "Сицилианская защита: ускоренный дракон, вариант Симагина",
    "Сицилианская защита: ускоренный дракон, разменный вариант",
    "Сицилианская защита: ускоренный дракон, система Мароци",
    "Сицилианская защита: ускоренный дракон, современный вариант",
    "Сицилианская защита: фланговый гамбит",
    "Сицилианская защита: французский вариант",
    "Сицилианская защита: французский вариант, открытый вариант",
    "Скандинавская защита",
    "Скандинавская защита: валенсийский вариант",
    "Скандинавская защита: валенсийский вариант, главный вариант (3... Qa5)",
    "Скандинавская защита: вариант Грюнфельда",
    "Скандинавская защита: вариант Губинского-Мельтса",
    "Скандинавская защита: вариант Ласкера",
    "Скандинавская защита: главный вариант (3... Qa5)",
    "Скандинавская защита: главный вариант (3... Qa5), вариант Мизеса",
    "Скандинавская защита: исландский гамбит",
    "Скандинавская защита: классический вариант",
    "Скандинавская защита: контратака Андерсена",
    "Скандинавская защита: переход в атаку Панова",
    "Скандинавская защита: португальский гамбит",
    "Скандинавская защита: португальский гамбит, классический вариант",
    "Скандинавская защита: современный вариант",
    "Скандинавская защита: современный вариант, фланговый гамбит",
    "Славяно-индийская защита",
    "Славянская защита",
    "Славянская защита: атака двух коней",
    "Славянская защита: вариант Алапина",
    "Славянская защита: вариант Алехина",
    "Славянская защита: вариант Брейера",
    "Славянская защита: вариант Смыслова",
    "Славянская защита: вариант Чебаненко",
    "Славянская защита: вариант Шлехтера",
    "Славянская защита: вариант трех коней",
    "Славянская защита: гамбит Геллера",
    "Славянская защита: контргамбит Винавера",
    "Славянская защита: разменный вариант",
    "Славянская защита: современный вариант",
    "Славянская защита: спокойный вариант",
    "Славянская защита: спокойный вариант, амстердамский вариант",
    "Славянская защита: спокойный вариант, защита Шаллопа",
    "Славянская защита: чешский вариант",
    "Славянская защита: чешский вариант, атака Краузе",
    "Славянская защита: чешский вариант, вариант Ласкера",
    "Славянская защита: чешский вариант, висбаденский вариант",
    "Славянская защита: чешский вариант, голландский вариант",
    "Славянская защита: чешский вариант, классическая система",
    "Современная защита",
    "Современная защита: атака слона",
    "Современная защита: вариант Авербаха",
    "Современная защита: вариант двух коней",
    "Старая индийская защита",
    "Старая индийская защита: вариант Яновского",
    "Старая индийская защита: вариант Яновского, вариант с фианкетто",
    "Старая индийская защита: вариант Яновского, главная линия",
    "Старая индийская защита: вариант двух коней",
    "Старая индийская защита: основной вариант",
    "Старая индийская защита: чешский вариант",
    "Староиндийская защита",
    "Староиндийская защита: атака четырех пешек",
    "Староиндийская защита: атака четырех пешек, разменный вариант",
    "Староиндийская защита: вариант Авербаха",
    "Староиндийская защита: вариант Авербаха, главная линия",
    "Староиндийская защита: вариант Земиша",
    "Староиндийская защита: вариант Земиша, закрытый вариант",
    "Староиндийская защита: вариант Земиша, ортодоксальный вариант",
    "Староиндийская защита: вариант Ларсена",
    "Староиндийская защита: вариант Макогонова",
    "Староиндийская защита: вариант Петросяна",
    "Староиндийская защита: вариант Петросяна, защита Кереса",
    "Староиндийская защита: вариант Смыслова",
    "Староиндийская защита: вариант с фианкетто",
    "Староиндийская защита: вариант с фианкетто, вариант Панно",
    "Староиндийская защита: вариант с фианкетто, вариант Симагина",
    "Староиндийская защита: вариант с фианкетто, венгерский вариант",
    "Староиндийская защита: вариант с фианкетто, классический вариант",
    "Староиндийская защита: вариант с фианкетто, югославский вариант",
    "Староиндийская защита: ортодоксальный вариант",
    "Староиндийская защита: ортодоксальный вариант, вариант Аронина-Тайманова",
    "Староиндийская защита: ортодоксальный вариант, классическая система",
    "Староиндийская защита: ортодоксальный вариант, система Глигорича-Тайманова",
    "Староиндийская защита: ортодоксальный вариант, штыковая атака",
    "Староиндийская защита: основной вариант",
    "Староиндийская защита: полуклассический вариант",
    "Староиндийская защита: полуклассический вариант, разменный вариант",
    "Староиндийская защита: разменный вариант",
    "Староиндийское начало",
    "Староиндийское начало: вариант Кереса",
    "Староиндийское начало: вариант Смыслова",
    "Староиндийское начало: вариант Спасского",
    "Староиндийское начало: сицилианский вариант",
    "Староиндийское начало: французский вариант",
    "Староиндийское начало: югославский вариант",
    "Ферзевый гамбит",
    "Французская защита",
    "Французская защита: атака Алехина-Шатара",
    "Французская защита: атака Алехина-Шатара, вариант Брейера",
    "Французская защита: атака Алехина-Шатара, вариант Мароци",
    "Французская защита: атака Алехина-Шатара, вариант Шпильмана",
    "Французская защита: атака Горвица",
    "Французская защита: вариант Винавера",
    "Французская защита: вариант Винавера, вариант Боголюбова",
    "Французская защита: вариант Винавера, вариант Петросяна",
    "Французская защита: вариант Винавера, вариант отравленной пешки",
    "Французская защита: вариант Винавера, вариант с отступлением",
    "Французская защита: вариант Винавера, вариант с продвижением пешки",
    "Французская защита: вариант Винавера, классический вариант",
    "Французская защита: вариант Винавера, отложенный размен",
    "Французская защита: вариант Винавера, позиционный вариант",
    "Французская защита: вариант Винавера, разменный вариант",
    "Французская защита: вариант Мак-Кетчона",
    "Французская защита: вариант Мак-Кетчона, вариант Бернштейна",
    "Французская защита: вариант Мак-Кетчона, вариант Боголюбова",
    "Французская защита: вариант Мак-Кетчона, вариант Ласкера",
    "Французская защита: вариант Мак-Кетчона, вариант Тартаковера",
    "Французская защита: вариант Мак-Кетчона, вариант Чигорина",
    "Французская защита: вариант Мак-Кетчона, вариант Яновского",
    "Французская защита: вариант Мак-Кетчона, вариант с продвижением пешки",
    "Французская защита: вариант Мак-Кетчона, разменный вариант",
    "Французская защита: вариант Паульсена",
    "Французская защита: вариант Рубинштейна",
    "Французская защита: вариант Стейница",
    "Французская защита: вариант Стейница, вариант Болеславского",
    "Французская защита: вариант Тарраша",
    "Французская защита: вариант Тарраша, вариант Ботвинника",
    "Французская защита: вариант Тарраша, вариант Морозевича",
    "Французская защита: вариант Тарраша, закрытый вариант",
    "Французская защита: вариант Тарраша, защита Гимара",
    "Французская защита: вариант Тарраша, защита Чистякова",
    "Французская защита: вариант Тарраша, ленинградский вариант",
    "Французская защита: вариант Тарраша, открытый вариант",
    "Французская защита: вариант Хеннебергера",
    "Французская защита: вариант Хехта",
    "Французская защита: вариант Чигорина",
    "Французская защита: вариант Шлехтера",
    "Французская защита: вариант двух коней",
    "Французская защита: вариант с продвижением пешки",
    "Французская защита: вариант с продвижением пешки, атака Нимцовича",
    "Французская защита: вариант с продвижением пешки, атака Паульсена",
    "Французская защита: вариант с продвижением пешки, вариант Стейница",
    "Французская защита: вариант с продвижением пешки, гамбит Милнера-Барри",
    "Французская защита: вариант с продвижением пешки, главная линия",
    "Французская защита: гамбит Маршалла",
    "Французская защита: гамбит Морфи",
    "Французская защита: классический вариант",
    "Французская защита: классический вариант, вариант Алапина",
    "Французская защита: классический вариант, вариант Берна",
    "Французская защита: классический вариант, вариант Рубинштейна",
    "Французская защита: классический вариант, вариант Стейница",
    "Французская защита: классический вариант, вариант Тарраша",
    "Французская защита: классический вариант, вариант Тартаковера",
    "Французская защита: классический вариант, основной вариант",
    "Французская защита: классический вариант, отложенный размен",
    "Французская защита: обратная защита Филидора",
    "Французская защита: основной вариант",
    "Французская защита: разменный вариант",
    "Французская защита: разменный вариант, вариант Боголюбова",
    "Французская защита: староиндийское начало",
    "Французская защита: фланговый гамбит",
    "Центральный дебют",
    "Центральный дебют: вариант Харузека",
    "Центральный дебют: вариант Эрме",
    "Центральный дебют: основной вариант",
    "Чешская защита",
    "Шотландская партия",
    "Шотландская партия: атака Горвица",
    "Шотландская партия: атака Паульсена",
    "Шотландская партия: вариант Мизеса",
    "Шотландская партия: вариант Паульсена",
    "Шотландская партия: вариант Романишина",
    "Шотландская партия: вариант Стейница",
    "Шотландская партия: вариант Тартаковера",
    "Шотландская партия: вариант Шмидта",
    "Шотландская партия: гамбит Геринга",
    "Шотландская партия: гамбит Геринга, главная линия",
    "Шотландская партия: классический вариант",
    "Шотландская партия: классический вариант, атака Блэкберна",
    "Шотландская партия: шотландский гамбит",
    "Шотландская партия: шотландский гамбит, вариант с продвижением пешки",
    "Шотландская партия: шотландский гамбит, отказанный гамбит Геринга",
};

// Код ECO, номер названия, ходы
const OpeningLine OPENINGS[] = {
    {"A00", 118, "a2a3"},
    {"A00", 118, "a2a3a7a5b2b4"},
    {"A00", 125, "a2a3e7e5b1c3"},
    {"A00", 176, "a2a4"},
    {"A00", 176, "a2a4a7a5"},
    {"A00", 177, "a2a4b7b5a4b5c8b7"},
    {"A00", 176, "a2a4b7b6d2d4d7d5b1c3b8d7"},
    {"A00", 176, "a2a4e7e5a1a3"},
    {"A00", 176, "a2a4e7e5a4a5d7d5e2e3f7f5a5a6"},
    {"A00", 176, "a2a4e7e5h2h4"},
    {"A00", 132, "b1a3"},
    {"A00", 132, "b1a3e7e5a3c4b8c6e2e4f7f5"},
    {"A00", 132, "b1a3g7g6g2g4"},
    {"A00", 125, "b1c3"},
    {"A00", 125, "b1c3b7b5"},
    {"A00", 125, "b1c3c7c5a1b1"},
    {"A00", 125, "b1c3c7c5b2b4"},
    {"A00", 125, "b1c3c7c5d2d4c5d4d1d4b8c6d4h4"},
    {"A00", 125, "b1c3c7c5g1f3b8c6d2d4c5d4f3d4"},
    {"A00", 125, "b1c3d7d5d2d3g8f6g2g3"},
    {"A00", 125, "b1c3d7d5e2e3e7e5d2d4f8b4"},
    {"A00", 125, "b1c3d7d5e2e4d5e4d2d3"},
    {"A00", 125, "b1c3d7d5e2e4d5e4f1c4"},
    {"A00", 125, "b1c3d7d5e2e4d5e4f2f3"},
    {"A00", 125, "b1c3d7d5f2f4d5d4c3e4c7c5"},
    {"A00", 125, "b1c3d7d5f2f4d5d4c3e4e7e5"},
    {"A00", 125, "b1c3d7d5f2f4d5d4c3e4e7e5g1f3"},
    {"A00", 125, "b1c3d7d5f2f4e7e5"},
    {"A00", 125, "b1c3d7d5f2f4g7g5"},
    {"A00", 125, "b1c3d7d6f2f4e7e5f4e5b8c6"},
    {"A00", 125, "b1c3e7e5"},
    {"A00", 125, "b1c3e7e5b2b3d7d5e2e4d5e4d2d3"},
    {"A00", 125, "b1c3e7e5d2d4e5d4d1d4b8c6d4a4"},
    {"A00", 125, "b1c3e7e5e2e3d7d5d1h5c8e6"},
    {"A00", 125, "b1c3e7e5e2e3d7d5d1h5g8f6"},
    {"A00", 125, "b1c3e7e5f2f4e5f4e2e4"},
    {"A00", 126, "b1c3e7e5g1f3b8c6d2d4"},
    {"A00", 125, "b1c3e7e5g1f3f8c5"},
    {"A00", 125, "b1c3f7f5e2e4f5e4d2d3"},
    {"A00", 125, "b1c3g7g6h2h4"},
    {"A00", 125, "b1c3g8f6g2g4"},
    {"A01", 135, "b2b3"},
    {"A01", 135, "b2b3b7b5"},
    {"A01", 138, "b2b3b7b6"},
    {"A01", 135, "b2b3c7c5"},
    {"A01", 137, "b2b3d7d5"},
    {"A01", 137, "b2b3d7d5c1a3"},
    {"A01", 139, "b2b3e7e5"},
    {"A01", 139, "b2b3e7e5c1b2b8c6"},
    {"A01", 139, "b2b3e7e5c1b2b8c6c2c4g8f6"},
    {"A01", 139, "b2b3e7e5c1b2b8c6e2e3"},
    {"A01", 139, "b2b3e7e5c1b2b8c6f2f4"},
    {"A01", 136, "b2b3f7f5"},
    {"A01", 136, "b2b3f7f5c1b2e7e6e2e4"},
    {"A01", 135, "b2b3g8f6"},
    {"A01", 135, "b2b3g8f6c1b2g7g6g2g4"},
    {"A00", 171, "b2b4"},
    {"A00", 173, "b2b4b7b5"},
    {"A00", 171, "b2b4b8c6"},
    {"A00", 171, "b2b4c7c5"},
    {"A00", 171, "b2b4c7c6"},
    {"A00", 171, "b2b4c7c6c1b2a7a5b4b5"},
    {"A00", 171, "b2b4c7c6c1b2a7a5b4b5c6b5e2e4"},
    {"A00", 171, "b2b4d7d5"},
    {"A00", 171, "b2b4d7d5c1b2c7c6a2a4"},
    {"A00", 172, "b2b4d7d5c1b2c8f5"},
    {"A00", 171, "b2b4d7d5c1b2d8d6"},
    {"A00", 171, "b2b4d7d5c1b2g8f6g1f3"},
    {"A06", 178, "b2b4d7d5g1f3"},
    {"A00", 171, "b2b4e7e5a2a3"},
    {"A00", 171, "b2b4e7e5c1b2c7c5"},
    {"A00", 175, "b2b4e7e5c1b2d7d6"},
    {"A00", 171, "b2b4e7e5c1b2f7f6b4b5"},
    {"A00", 171, "b2b4e7e5c1b2f7f6e2e4"},
    {"A00", 171, "b2b4e7e6c1b2g8f6b4b5a7a6"},
    {"A00", 171, "b2b4e7e6c1b2g8f6b4b5b7b6"},
    {"A00", 171, "b2b4e7e6c1b2g8f6b4b5d7d5e2e3"},
    {"A00", 171, "b2b4f7f5"},
    {"A00", 174, "b2b4g8f6c1b2g7g6"},
    {"A00", 174, "b2b4g8f6c1b2g7g6e2e4"},
    {"A00", 171, "b2b4g8h6"},
    {"A00", 759, "c2c3"},
    {"A10", 1, "c2c4"},
    {"A10", 19, "c2c4b7b5"},
    {"A10", 1, "c2c4b8c6"},
    {"A30", 32, "c2c4c7c5"},
    {"A34", 38, "c2c4c7c5b1c3"},
    {"A35", 34, "c2c4c7c5b1c3b8c6"},
    {"A36", 34, "c2c4c7c5b1c3b8c6g2g3"},
    {"A34", 36, "c2c4c7c5b1c3g8f6g1f3"},
    {"A35", 36, "c2c4c7c5b1c3g8f6g1f3e7e5"},
    {"A30", 43, "c2c4c7c5b2b4"},
    {"A36", 40, "c2c4c7c5e2e4b8c6b1c3g7g6g2g3f8g7f1g2"},
    {"A30", 32, "c2c4c7c5g1f3"},
    {"D32", 390, "c2c4c7c5g1f3b8c6b1c3g8f6e2e3e7e6d2d4d7d5c4d5e6d5"},
    {"A35", 37, "c2c4c7c5g1f3g8f6b1c3b8c6"},
    {"D41", 637, "c2c4c7c5g1f3g8f6b1c3b8c6g2g3d7d5d2d4e7e6"},
    {"A35", 37, "c2c4c7c5g1f3g8f6b1c3b8c6g2g3e7e6"},
    {"A34", 33, "c2c4c7c5g1f3g8f6b1c3d7d5c4d5f6d5g2g3b8c6f1g2d5c7"},
    {"A30", 32, "c2c4c7c5g1f3g8f6b2b4"},
    {"A36", 32, "c2c4c7c5g2g3g7g6f1g2f8g7b1c3b8c6"},
    {"A11", 41, "c2c4c7c6"},
    {"A11", 162, "c2c4c7c6g1f3d7d5e2e3"},
    {"A11", 162, "c2c4c7c6g1f3d7d5e2e3g8f6d1c2"},
    {"A11", 162, "c2c4c7c6g1f3d7d5g2g3g8f6b2b3g7g6"},
    {"A11", 162, "c2c4c7c6g1f3d7d5g2g3g8f6f1g2"},
    {"A11", 162, "c2c4c7c6g1f3d7d5g2g3g8f6f1g2c8f5"},
    {"A11", 162, "c2c4c7c6g1f3d7d5g2g3g8f6f1g2d5c4"},
    {"A10", 10, "c2c4d7d5"},
    {"A10", 10, "c2c4d7d5c4d5d8d5b1c3d5a5"},
    {"A10", 10, "c2c4d7d5c4d5e7e6"},
    {"A10", 10, "c2c4d7d5c4d5g8f6"},
    {"A20", 22, "c2c4e7e5"},
    {"A21", 22, "c2c4e7e5b1c3"},
    {"A25", 29, "c2c4e7e5b1c3b8c6"},
    {"A27", 29, "c2c4e7e5b1c3b8c6g1f3"},
    {"A21", 29, "c2c4e7e5b1c3b8c6g2g3d7d6f1g2c8e6"},
    {"A25", 20, "c2c4e7e5b1c3b8c6g2g3g7g6a1b1g8h6f1g2f8g7"},
    {"A25", 24, "c2c4e7e5b1c3b8c6g2g3g7g6f1g2f8g7"},
    {"A26", 30, "c2c4e7e5b1c3b8c6g2g3g7g6f1g2f8g7d2d3d7d6e2e4"},
    {"A25", 20, "c2c4e7e5b1c3b8c6g2g3g7g6f1g2f8g7e2e3d7d6g1e2g8h6"},
    {"A21", 22, "c2c4e7e5b1c3d7d6g1f3"},
    {"A21", 28, "c2c4e7e5b1c3d7d6g1f3c8g4"},
    {"A21", 27, "c2c4e7e5b1c3d7d6g2g3c7c6"},
    {"A21", 22, "c2c4e7e5b1c3f8b4"},
    {"A22", 25, "c2c4e7e5b1c3g8f6"},
    {"A22", 25, "c2c4e7e5b1c3g8f6f2f4"},
    {"A28", 26, "c2c4e7e5b1c3g8f6g1f3b8c6"},
    {"A28", 26, "c2c4e7e5b1c3g8f6g1f3b8c6a2a3"},
    {"A28", 26, "c2c4e7e5b1c3g8f6g1f3b8c6d2d3"},
    {"A28", 26, "c2c4e7e5b1c3g8f6g1f3b8c6d2d4e5e4"},
    {"A28", 26, "c2c4e7e5b1c3g8f6g1f3b8c6e2e3"},
    {"A28", 42, "c2c4e7e5b1c3g8f6g1f3b8c6e2e4"},
    {"A29", 26, "c2c4e7e5b1c3g8f6g1f3b8c6g2g3"},
    {"A29", 26, "c2c4e7e5b1c3g8f6g1f3b8c6g2g3f8b4"},
    {"A22", 25, "c2c4e7e5b1c3g8f6g1f3e5e4f3g5b7b5"},
    {"A22", 25, "c2c4e7e5b1c3g8f6g1f3e5e4f3g5c7c6"},
    {"A22", 25, "c2c4e7e5b1c3g8f6g1f3e5e4f3g5f6g4"},
    {"A22", 12, "c2c4e7e5b1c3g8f6g2g3"},
    {"A29", 26, "c2c4e7e5b1c3g8f6g2g3b8c6f1g2d7d6d2d3f8e7g1f3e8g8"},
    {"A23", 25, "c2c4e7e5b1c3g8f6g2g3c7c6"},
    {"A22", 25, "c2c4e7e5b1c3g8f6g2g3d7d5"},
    {"A22", 25, "c2c4e7e5b1c3g8f6g2g3f8b4"},
    {"A25", 29, "c2c4e7e5b1c3g8f6g2g3f8b4e2e4e8g8g1e2b8c6f1g2"},
    {"A29", 26, "c2c4e7e5b1c3g8f6g2g3f8b4f1g2e8g8g1f3f8e8e1g1e5e4f3d4b8c6"},
    {"A23", 25, "c2c4e7e5b1c3g8f6g2g3f8c5f1g2c7c6"},
    {"A24", 25, "c2c4e7e5b1c3g8f6g2g3g7g6"},
    {"A20", 22, "c2c4e7e5e2e3g8f6f2f4e5f4g1f3"},
    {"A20", 23, "c2c4e7e5g1f3"},
    {"A20", 23, "c2c4e7e5g1f3e5e4"},
    {"A25", 29, "c2c4e7e5g2g3g8f6f1g2b8c6b1c3f8b4c3d5"},
    {"A25", 29, "c2c4e7e5g2g3g8f6f1g2b8c6b1c3f8b4e2e4d7d6g1e2"},
    {"A29", 26, "c2c4e7e5g2g3g8f6f1g2d7d5c4d5f6d5g1f3b8c6"},
    {"A20", 22, "c2c4e7e5g2g3h7h5"},
    {"A13", 13, "c2c4e7e6"},
    {"A18", 11, "c2c4e7e6b1c3g8f6e2e4"},
    {"A18", 11, "c2c4e7e6b1c3g8f6e2e4b8c6"},
    {"A19", 11, "c2c4e7e6b1c3g8f6e2e4c7c5"},
    {"A19", 4, "c2c4e7e6b1c3g8f6e2e4c7c5e4e5f6g8"},
    {"A18", 11, "c2c4e7e6b1c3g8f6e2e4d7d5e4e5"},
    {"A17", 7, "c2c4e7e6b1c3g8f6g1f3b7b6"},
    {"A17", 4, "c2c4e7e6b1c3g8f6g1f3f8b4g2g4"},
    {"A40", 0, "c2c4e7e6d2d4b7b6b1c3c8b7e2e4f7f5d4d5"},
    {"A40", 0, "c2c4e7e6d2d4b7b6b1c3c8b7e2e4f7f5e4f5g8f6"},
    {"A32", 32, "c2c4e7e6d2d4c7c5g1f3c5d4f3d4g8f6"},
    {"A13", 13, "c2c4e7e6g1f3"},
    {"A13", 13, "c2c4e7e6g1f3d7d5"},
    {"A13", 13, "c2c4e7e6g1f3d7d5g2g3c7c5"},
    {"A13", 13, "c2c4e7e6g1f3d7d5g2g3c7c6"},
    {"A13", 21, "c2c4e7e6g1f3d7d5g2g3g8f6"},
    {"A07", 948, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2b7b6e1g1"},
    {"A13", 16, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2c7c5b2b3b8c6e1g1f8e7"},
    {"A13", 14, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2f8d6"},
    {"A13", 31, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2f8e7"},
    {"A14", 17, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2f8e7b2b3"},
    {"E06", 526, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2f8e7d2d4e8g8e1g1c7c6"},
    {"A14", 17, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2f8e7e1g1"},
    {"A14", 15, "c2c4e7e6g1f3d7d5g2g3g8f6f1g2f8e7e1g1c7c5c4d5f6d5b1c3b8c6"},
    {"A33", 32, "c2c4e7e6g1f3g8f6b1c3c7c5d2d4b8c6g2g3c5d4f3d4d8b6"},
    {"A33", 32, "c2c4e7e6g1f3g8f6b1c3c7c5d2d4c5d4f3d4b8c6"},
    {"A30", 39, "c2c4e7e6g1f3g8f6b1c3c7c5g2g3b7b6f1g2c8b7e1g1f8e7"},
    {"A15", 6, "c2c4e7e6g1f3g8f6g2g3a7a6"},
    {"A15", 7, "c2c4e7e6g1f3g8f6g2g3b7b6f1g2c8b7"},
    {"A13", 13, "c2c4e7e6g1f3g8f6g2g3d7d5f1g2c7c6"},
    {"A13", 13, "c2c4e7e6g1f3g8f6g2g3d7d5f1g2d5c4"},
    {"A10", 2, "c2c4f7f5"},
    {"A10", 2, "c2c4f7f5b1c3g8f6e2e4"},
    {"A10", 2, "c2c4f7f5b1c3g8f6e2e4f5e4g2g4"},
    {"A10", 2, "c2c4f7f5e2e4"},
    {"A10", 2, "c2c4f7f5g1f3d7d6e2e4"},
    {"A10", 2, "c2c4f7f5g2g4"},
    {"A10", 1, "c2c4g7g5"},
    {"A10", 1, "c2c4g7g5d2d4e7e5"},
    {"A10", 1, "c2c4g7g5d2d4f8g7"},
    {"A10", 18, "c2c4g7g6"},
    {"A10", 30, "c2c4g7g6b1c3f8g7g2g3g8f6f1g2e8g8e2e4d7d6g1e2e7e5e1g1c7c6d2d3a7a6"},
    {"A10", 18, "c2c4g7g6e2e4e7e5"},
    {"A15", 4, "c2c4g8f6"},
    {"A16", 4, "c2c4g8f6b1c3"},
    {"A34", 35, "c2c4g8f6b1c3c7c5g2g3"},
    {"A34", 33, "c2c4g8f6b1c3c7c5g2g3d7d5c4d5f6d5f1g2d5c7"},
    {"A16", 3, "c2c4g8f6b1c3d7d5"},
    {"A16", 4, "c2c4g8f6b1c3d7d5c4d5f6d5g1f3"},
    {"A16", 4, "c2c4g8f6b1c3d7d5c4d5f6d5g1f3g7g6"},
    {"A16", 3, "c2c4g8f6b1c3d7d5c4d5f6d5g1f3g7g6g2g3f8g7f1g2e7e5"},
    {"A16", 4, "c2c4g8f6b1c3d7d5c4d5f6d5g2g3g7g6f1g2d5b6"},
    {"A16", 4, "c2c4g8f6b1c3d7d5c4d5f6d5g2g3g7g6f1g2d5c3"},
    {"A17", 8, "c2c4g8f6b1c3e7e6"},
    {"A17", 5, "c2c4g8f6b1c3e7e6g1f3f8b4"},
    {"A15", 4, "c2c4g8f6b1c3g7g6g1f3f8g7e2e4"},
    {"A15", 171, "c2c4g8f6b2b4"},
    {"A31", 32, "c2c4g8f6d2d4c7c5g1f3"},
    {"A10", 4, "c2c4g8f6e2e4"},
    {"A15", 4, "c2c4g8f6g1f3"},
    {"A15", 7, "c2c4g8f6g1f3b7b6"},
    {"A38", 32, "c2c4g8f6g1f3c7c5b1c3b8c6g2g3g7g6f1g2f8g7"},
    {"A12", 164, "c2c4g8f6g1f3c7c6b2b3d7d5c1b2c8g4"},
    {"A15", 4, "c2c4g8f6g1f3d7d5"},
    {"A15", 4, "c2c4g8f6g1f3d7d5c4d5f6d5"},
    {"A15", 4, "c2c4g8f6g1f3d7d6"},
    {"A13", 4, "c2c4g8f6g1f3e7e6g2g3a7a6f1g2b7b5"},
    {"A15", 9, "c2c4g8f6g1f3g7g6"},
    {"A15", 171, "c2c4g8f6g1f3g7g6b2b4"},
    {"A15", 9, "c2c4g8f6g1f3g7g6g2g3b7b6f1g2c8b7"},
    {"A15", 9, "c2c4g8f6g1f3g7g6g2g3c7c6"},
    {"A15", 9, "c2c4g8f6g1f3g7g6g2g3d7d5"},
    {"A38", 32, "c2c4g8f6g1f3g7g6g2g3f8g7f1g2e8g8e1g1c7c5b1c3b8c6d2d3"},
    {"A12", 162, "c2c4g8f6g2g3c7c6g1f3d7d5b2b3"},
    {"A12", 162, "c2c4g8f6g2g3c7c6g1f3d7d5b2b3c8f5"},
    {"A12", 162, "c2c4g8f6g2g3c7c6g1f3d7d5b2b3c8g4"},
    {"A12", 162, "c2c4g8f6g2g3c7c6g1f3d7d5b2b3d5c4"},
    {"D71", 542, "c2c4g8f6g2g3g7g6f1g2f8g7d2d4d7d5c4d5f6d5g1f3"},
    {"A00", 140, "d2d3"},
    {"A00", 140, "d2d3c7c5b1c3b8c6g2g3"},
    {"A00", 140, "d2d3e7e5"},
    {"A00", 140, "d2d3g7g6g2g4"},
    {"A40", 199, "d2d4"},
    {"A40", 667, "d2d4b7b5"},
    {"A40", 667, "d2d4b7b5e2e4c8b7f1b5"},
    {"A40", 0, "d2d4b7b6"},
    {"A40", 0, "d2d4b7b6c2c4c8b7b1c3e7e5"},
    {"A40", 342, "d2d4b8c6"},
    {"A40", 342, "d2d4b8c6c2c4e7e5d4d5c6d4"},
    {"A40", 342, "d2d4b8c6c2c4e7e5d4d5c6e7"},
    {"A40", 342, "d2d4b8c6c2c4e7e5d4e5c6e5b1c3e5c4"},
    {"A43", 277, "d2d4c7c5"},
    {"A43", 277, "d2d4c7c5b2b4"},
    {"A43", 199, "d2d4c7c5c2c4c5d4e2e3"},
    {"A43", 277, "d2d4c7c5d4c5"},
    {"A43", 277, "d2d4c7c5d4c5b7b6"},
    {"A43", 277, "d2d4c7c5d4c5b8a6"},
    {"A43", 277, "d2d4c7c5d4d5"},
    {"A43", 277, "d2d4c7c5d4d5b8a6"},
    {"A43", 277, "d2d4c7c5d4d5d7d6"},
    {"A43", 277, "d2d4c7c5d4d5d7d6b1c3g7g6"},
    {"A44", 277, "d2d4c7c5d4d5e7e5"},
    {"A44", 277, "d2d4c7c5d4d5e7e5e2e4d7d6"},
    {"A43", 277, "d2d4c7c5d4d5f7f5"},
    {"A43", 277, "d2d4c7c5d4d5f7f5e2e4"},
    {"A43", 277, "d2d4c7c5d4d5g8f6"},
    {"A43", 277, "d2d4c7c5d4d5g8f6b1c3d8a5"},
    {"A43", 277, "d2d4c7c5d4d5g8f6g1f3"},
    {"A43", 277, "d2d4c7c5g1f3c5d4b2b4"},
    {"A43", 277, "d2d4c7c5g1f3c5d4b2b4e7e5"},
    {"A40", 199, "d2d4c7c6c2c4d7d6"},
    {"A40", 880, "d2d4c7c6g1f3g8f6c2c4b7b5"},
    {"D00", 199, "d2d4d7d5"},
    {"D00", 208, "d2d4d7d5b1c3"},
    {"D00", 208, "d2d4d7d5b1c3c7c5"},
    {"D00", 208, "d2d4d7d5b1c3c8f5"},
    {"D00", 208, "d2d4d7d5b1c3c8g4"},
    {"D00", 208, "d2d4d7d5b1c3e7e5"},
    {"D00", 208, "d2d4d7d5b1c3e7e6"},
    {"D01", 762, "d2d4d7d5b1c3e7e6c1f4"},
    {"D01", 762, "d2d4d7d5b1c3g8f6c1f4"},
    {"D01", 762, "d2d4d7d5b1c3g8f6c1f4e7e6"},
    {"D01", 762, "d2d4d7d5b1c3g8f6c1f4g7g6"},
    {"D00", 208, "d2d4d7d5b1c3h7h5"},
    {"D00", 215, "d2d4d7d5c1f4"},
    {"D00", 215, "d2d4d7d5c1f4c7c5"},
    {"D00", 215, "d2d4d7d5c1f4c7c5d4c5"},
    {"D00", 215, "d2d4d7d5c1f4c7c5e2e4"},
    {"D00", 215, "d2d4d7d5c1f4c7c5e2e4d5e4"},
    {"D00", 203, "d2d4d7d5c1g5"},
    {"D00", 203, "d2d4d7d5c1g5c8g4"},
    {"D06", 949, "d2d4d7d5c2c4"},
    {"D06", 576, "d2d4d7d5c2c4b7b5"},
    {"D07", 608, "d2d4d7d5c2c4b8c6"},
    {"D07", 608, "d2d4d7d5c2c4b8c6b1c3"},
    {"D07", 608, "d2d4d7d5c2c4b8c6b1c3d5c4"},
    {"D07", 609, "d2d4d7d5c2c4b8c6b1c3d5c4g1f3"},
    {"D07", 609, "d2d4d7d5c2c4b8c6b1c3d5c4g1f3g8f6"},
    {"D07", 608, "d2d4d7d5c2c4b8c6b1c3e7e5"},
    {"D07", 608, "d2d4d7d5c2c4b8c6b1c3e7e6g1f3g8f6"},
    {"D07", 611, "d2d4d7d5c2c4b8c6c4d5d8d5"},
    {"D07", 610, "d2d4d7d5c2c4b8c6g1f3c8g4"},
    {"D07", 610, "d2d4d7d5c2c4b8c6g1f3c8g4d1a4"},
    {"D07", 608, "d2d4d7d5c2c4b8c6g1f3e7e5"},
    {"D06", 578, "d2d4d7d5c2c4c7c5"},
    {"D06", 578, "d2d4d7d5c2c4c7c5c4d5g8f6"},
    {"D06", 577, "d2d4d7d5c2c4c7c5d4c5d5d4"},
    {"D40", 637, "d2d4d7d5c2c4c7c5g1f3g8f6b1c3e7e6e2e3b8c6f1d3"},
    {"D10", 881, "d2d4d7d5c2c4c7c6"},
    {"D10", 881, "d2d4d7d5c2c4c7c6b1c3"},
    {"D10", 881, "d2d4d7d5c2c4c7c6b1c3d5c4"},
    {"D10", 881, "d2d4d7d5c2c4c7c6b1c3d5c4e2e4"},
    {"D10", 891, "d2d4d7d5c2c4c7c6b1c3e7e5"},
    {"D10", 891, "d2d4d7d5c2c4c7c6b1c3e7e5e2e4"},
    {"D45", 658, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3"},
    {"D45", 664, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7"},
    {"D46", 659, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7b2b3f8d6c1b2e8g8f1d3"},
    {"D45", 655, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7d1c2"},
    {"D46", 659, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7d1c2b7b6b2b3c8b7f1d3"},
    {"D46", 658, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7d1c2b7b6b2b3c8b7f1d3f8e7e1g1e8g8c1b2"},
    {"D46", 659, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7d1c2f8d6b2b3e8g8c1b2d8e7f1d3"},
    {"D46", 659, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7d1c2f8d6b2b3e8g8c1b2f8e8f1d3"},
    {"D46", 658, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7f1d3"},
    {"D47", 660, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7f1d3d5c4d3c4b7b5"},
    {"D48", 662, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7f1d3d5c4d3c4b7b5c4d3a7a6e3e4c6c5e4e5"},
    {"D49", 661, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7f1d3d5c4d3c4b7b5c4d3a7a6e3e4c6c5e4e5c5d4c3b5"},
    {"D46", 659, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7f1d3d5c4d3c4b7b5c4d3f8d6e1g1c8b7a2a3e8g8d1c2"},
    {"D46", 659, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7f1d3f8d6"},
    {"D46", 652, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3e7e6g1f3b8d7f1d3f8e7"},
    {"D94", 289, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3g7g6g1f3f8g7f1d3e8g8e1g1c8f5"},
    {"D94", 298, "d2d4d7d5c2c4c7c6b1c3g8f6e2e3g7g6g1f3f8g7f1d3e8g8e1g1c8g4"},
    {"D49", 660, "d2d4d7d5c2c4c7c6b1c3g8f6g1f3e7e6e2e3b8d7f1d3d5c4d3c4b7b5c4d3a7a6e3e4c6c5e4e5c5d4c3b5d7e5f3e5a6b5e1g1d8d5d1e2c8a6c1g5"},
    {"D10", 892, "d2d4d7d5c2c4c7c6c4d5"},
    {"D10", 881, "d2d4d7d5c2c4c7c6e2e4"},
    {"D11", 893, "d2d4d7d5c2c4c7c6g1f3"},
    {"D46", 659, "d2d4d7d5c2c4c7c6g1f3e7e6e2e3g8f6b1c3f8d6f1d3d5c4d3c4b7b5c4d3b8d7e1g1e8g8d1c2"},
    {"D15", 889, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3"},
    {"D15", 887, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3a7a6"},
    {"D15", 882, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4"},
    {"D16", 883, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4"},
    {"D16", 886, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4b8a6"},
    {"D17", 897, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5"},
    {"D18", 902, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5e2e3"},
    {"D18", 899, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5e2e3b8a6"},
    {"D19", 901, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5e2e3e7e6f1c4f8b4e1g1"},
    {"D19", 902, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5e2e3e7e6f1c4f8b4e1g1e8g8d1e2"},
    {"D19", 901, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5e2e3e7e6f1c4f8b4e1g1e8g8d1e2f6e4g2g4"},
    {"D17", 898, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5f3e5"},
    {"D17", 900, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4a2a4c8f5f3e5e7e6"},
    {"D15", 884, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4e2e3"},
    {"D15", 890, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d5c4e2e4"},
    {"D15", 889, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3d8b6"},
    {"D43", 650, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6"},
    {"D52", 576, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5b8d7e2e3"},
    {"D52", 612, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5b8d7e2e3d8a5"},
    {"D52", 616, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5b8d7e2e3d8a5c4d5f6d5"},
    {"D52", 615, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5b8d7e2e3d8a5f3d2d5c4"},
    {"D52", 613, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5b8d7e2e3d8a5f3d2f8b4d1c2"},
    {"D44", 653, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5d5c4e2e4"},
    {"D43", 663, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5h7h6g5f6d8f6"},
    {"D43", 651, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6c1g5h7h6g5h4"},
    {"D45", 655, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6e2e3b8d7d1c2f8d6e3e4"},
    {"D45", 655, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6e2e3b8d7d1c2f8d6g2g4"},
    {"D48", 660, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6e2e3b8d7f1d3d5c4d3c4b7b5c4d3a7a6e3e4c6c5d4d5"},
    {"D49", 660, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6e2e3b8d7f1d3d5c4d3c4b7b5c4d3a7a6e3e4c6c5e4e5c5d4c3b5d7e5"},
    {"D47", 660, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3e7e6e2e3b8d7f1d3d5c4d3c4b7b5c4d3b5b4"},
    {"D15", 888, "d2d4d7d5c2c4c7c6g1f3g8f6b1c3g7g6"},
    {"D11", 885, "d2d4d7d5c2c4c7c6g1f3g8f6b1d2"},
    {"D11", 893, "d2d4d7d5c2c4c7c6g1f3g8f6c1g5"},
    {"D13", 892, "d2d4d7d5c2c4c7c6g1f3g8f6c4d5c6d5"},
    {"E09", 526, "d2d4d7d5c2c4c7c6g1f3g8f6d1c2e7e6b1d2f8e7g2g3b8d7f1g2e8g8e1g1b7b5"},
    {"D11", 894, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3"},
    {"D12", 896, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3c8f5"},
    {"D13", 892, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3c8f5c4d5c6d5b1c3"},
    {"D12", 895, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3c8f5c4d5c6d5b1c3e7e6f3e5f6d7"},
    {"D11", 894, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3c8g4"},
    {"D30", 666, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3e7e6b1d2"},
    {"D30", 576, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3e7e6b1d2b8d7f1d3c6c5"},
    {"D30", 585, "d2d4d7d5c2c4c7c6g1f3g8f6e2e3e7e6b1d2f6e4f1d3f7f5"},
    {"D06", 584, "d2d4d7d5c2c4c8f5"},
    {"D06", 584, "d2d4d7d5c2c4c8f5b1c3e7e6d1b3"},
    {"D06", 584, "d2d4d7d5c2c4c8f5b1c3e7e6g1f3b8c6"},
    {"D06", 584, "d2d4d7d5c2c4c8f5d1b3"},
    {"D20", 723, "d2d4d7d5c2c4d5c4"},
    {"D20", 723, "d2d4d7d5c2c4d5c4d1a4"},
    {"D20", 738, "d2d4d7d5c2c4d5c4e2e3"},
    {"D27", 729, "d2d4d7d5c2c4d5c4e2e3g8f6f1c4e7e6g1f3c7c5e1g1a7a6e3e4"},
    {"D20", 723, "d2d4d7d5c2c4d5c4e2e4"},
    {"D20", 739, "d2d4d7d5c2c4d5c4e2e4b7b5"},
    {"D20", 739, "d2d4d7d5c2c4d5c4e2e4b8c6"},
    {"D20", 739, "d2d4d7d5c2c4d5c4e2e4c7c5"},
    {"D20", 739, "d2d4d7d5c2c4d5c4e2e4c7c5d4d5b7b5"},
    {"D20", 739, "d2d4d7d5c2c4d5c4e2e4e7e5"},
    {"D20", 739, "d2d4d7d5c2c4d5c4e2e4e7e5f1c4"},
    {"D20", 723, "d2d4d7d5c2c4d5c4e2e4f7f5"},
    {"D20", 740, "d2d4d7d5c2c4d5c4e2e4g8f6"},
    {"D21", 737, "d2d4d7d5c2c4d5c4g1f3"},
    {"D22", 727, "d2d4d7d5c2c4d5c4g1f3a7a6"},
    {"D22", 727, "d2d4d7d5c2c4d5c4g1f3a7a6e2e3b7b5"},
    {"D21", 727, "d2d4d7d5c2c4d5c4g1f3a7a6e2e4"},
    {"D21", 737, "d2d4d7d5c2c4d5c4g1f3b7b5"},
    {"D21", 737, "d2d4d7d5c2c4d5c4g1f3b8d7"},
    {"D21", 737, "d2d4d7d5c2c4d5c4g1f3c7c5"},
    {"D21", 737, "d2d4d7d5c2c4d5c4g1f3e7e6"},
    {"D27", 730, "d2d4d7d5c2c4d5c4g1f3e7e6e2e3g8f6f1c4f8e7e1g1e8g8b1c3a7a6a2a4c7c5"},
    {"D23", 737, "d2d4d7d5c2c4d5c4g1f3g8f6"},
    {"D24", 726, "d2d4d7d5c2c4d5c4g1f3g8f6b1c3"},
    {"D24", 728, "d2d4d7d5c2c4d5c4g1f3g8f6b1c3a7a6e2e4"},
    {"D23", 736, "d2d4d7d5c2c4d5c4g1f3g8f6d1a4"},
    {"D25", 737, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3"},
    {"D25", 737, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3c8e6"},
    {"D25", 737, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3c8g4"},
    {"D26", 737, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6"},
    {"D27", 732, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4a7a6b1c3b7b5c4b3c8b7e1g1c7c5"},
    {"D26", 729, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5"},
    {"D26", 735, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5d1e2a7a6d4c5f8c5e1g1b8c6e3e4b7b5e4e5"},
    {"D27", 732, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5e1g1a7a6"},
    {"D27", 730, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5e1g1a7a6a2a4"},
    {"D28", 733, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5e1g1a7a6d1e2"},
    {"D28", 734, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5e1g1a7a6d1e2b7b5c4b3b8c6f1d1c5c4b3c2c6b4b1c3b4c2e2c2c8b7d4d5d8c7"},
    {"D27", 725, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5e1g1a7a6d4c5f8c5"},
    {"D26", 731, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5e1g1b8c6"},
    {"D26", 731, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3e7e6f1c4c7c5e1g1c5d4"},
    {"D25", 724, "d2d4d7d5c2c4d5c4g1f3g8f6e2e3g7g6"},
    {"D08", 617, "d2d4d7d5c2c4e7e5"},
    {"D08", 618, "d2d4d7d5c2c4e7e5d4e5d5d4e2e4"},
    {"D08", 617, "d2d4d7d5c2c4e7e5d4e5d5d4g1f3"},
    {"D08", 622, "d2d4d7d5c2c4e7e5d4e5d5d4g1f3b8c6b1d2"},
    {"D08", 619, "d2d4d7d5c2c4e7e5d4e5d5d4g1f3b8c6b1d2f7f6"},
    {"D09", 620, "d2d4d7d5c2c4e7e5d4e5d5d4g1f3b8c6g2g3"},
    {"D08", 621, "d2d4d7d5c2c4e7e5d4e5d5d4g1f3c7c5"},
    {"D30", 576, "d2d4d7d5c2c4e7e6"},
    {"D31", 576, "d2d4d7d5c2c4e7e6b1c3"},
    {"D31", 592, "d2d4d7d5c2c4e7e6b1c3a7a6"},
    {"D32", 381, "d2d4d7d5c2c4e7e6b1c3c7c5"},
    {"D32", 381, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5c5d4"},
    {"D32", 604, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5"},
    {"D32", 381, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5d4c5d5d4c3a4b7b5"},
    {"D32", 383, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5e2e4"},
    {"D32", 382, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3"},
    {"D32", 604, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3b8c6c1g5f8e7"},
    {"D33", 391, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3b8c6g2g3"},
    {"D34", 384, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3b8c6g2g3g8f6f1g2f8e7e1g1e8g8"},
    {"D34", 388, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3b8c6g2g3g8f6f1g2f8e7e1g1e8g8c1g5c5c4"},
    {"D34", 387, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3b8c6g2g3g8f6f1g2f8e7e1g1e8g8c1g5c5d4f3d4h7h6g5e3c8g4"},
    {"D34", 389, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3b8c6g2g3g8f6f1g2f8e7e1g1e8g8c1g5c5d4f3d4h7h6g5e3f8e8"},
    {"D34", 386, "d2d4d7d5c2c4e7e6b1c3c7c5c4d5e6d5g1f3b8c6g2g3g8f6f1g2f8e7e1g1e8g8d4c5e7c5c3a4"},
    {"D32", 390, "d2d4d7d5c2c4e7e6b1c3c7c5e2e3g8f6g1f3b8c6"},
    {"D31", 650, "d2d4d7d5c2c4e7e6b1c3c7c6"},
    {"D31", 650, "d2d4d7d5c2c4e7e6b1c3c7c6e2e3f7f5"},
    {"D48", 660, "d2d4d7d5c2c4e7e6b1c3c7c6e2e3g8f6g1f3a7a6f1d3d5c4d3c4b7b5c4d3c6c5a2a4"},
    {"D48", 660, "d2d4d7d5c2c4e7e6b1c3c7c6e2e3g8f6g1f3a7a6f1d3d5c4d3c4b7b5c4d3c6c5e1g1c8b7d1e2"},
    {"D48", 660, "d2d4d7d5c2c4e7e6b1c3c7c6e2e3g8f6g1f3b8d7f1d3d5c4d3c4b7b5c4d3a7a6e3e4b5b4"},
    {"D31", 656, "d2d4d7d5c2c4e7e6b1c3c7c6e2e4"},
    {"D31", 657, "d2d4d7d5c2c4e7e6b1c3c7c6e2e4d5e4c3e4f8b4c1d2"},
    {"D31", 654, "d2d4d7d5c2c4e7e6b1c3c7c6g1f3d5c4"},
    {"D31", 643, "d2d4d7d5c2c4e7e6b1c3c7c6g1f3d5c4a2a4f8b4e2e3b7b5c1d2a7a5"},
    {"D31", 643, "d2d4d7d5c2c4e7e6b1c3c7c6g1f3d5c4e2e3b7b5a2a4f8b4c1d2d8e7"},
    {"D45", 664, "d2d4d7d5c2c4e7e6b1c3c7c6g1f3g8f6e2e3b8d7b2b3f8d6c1b2e8g8f1e2"},
    {"D45", 665, "d2d4d7d5c2c4e7e6b1c3c7c6g1f3g8f6e2e3b8d7f3e5"},
    {"D31", 587, "d2d4d7d5c2c4e7e6b1c3f8e7"},
    {"D37", 580, "d2d4d7d5c2c4e7e6b1c3f8e7g1f3g8f6c1f4e8g8e2e3b7b6"},
    {"D53", 590, "d2d4d7d5c2c4e7e6b1c3f8e7g1f3g8f6c1g5h7h6g5h4e8g8a1c1d5c4"},
    {"D58", 607, "d2d4d7d5c2c4e7e6b1c3f8e7g1f3g8f6c1g5h7h6g5h4e8g8e2e3b7b6c4d5e6d5"},
    {"D59", 606, "d2d4d7d5c2c4e7e6b1c3f8e7g1f3g8f6c1g5h7h6g5h4e8g8e2e3b7b6c4d5f6d5"},
    {"D56", 596, "d2d4d7d5c2c4e7e6b1c3f8e7g1f3g8f6c1g5h7h6g5h4e8g8e2e3f6e4"},
    {"D57", 598, "d2d4d7d5c2c4e7e6b1c3f8e7g1f3g8f6c1g5h7h6g5h4e8g8e2e3f6e4h4e7d8e7c4d5e4c3b2c3"},
    {"D35", 576, "d2d4d7d5c2c4e7e6b1c3g8f6"},
    {"D35", 579, "d2d4d7d5c2c4e7e6b1c3g8f6c1f4"},
    {"D50", 649, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5"},
    {"D51", 649, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5b8d7"},
    {"D51", 589, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5b8d7e2e3c7c6a2a3"},
    {"D52", 612, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5b8d7e2e3c7c6g1f3d8a5f3d2f8b4d1c2e8g8g5h4"},
    {"D52", 614, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5b8d7e2e3c7c6g1f3d8a5g5f6"},
    {"D51", 623, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5b8d7e2e3f8b4"},
    {"D51", 588, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5b8d7g1f3c7c6e2e4"},
    {"D50", 649, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5c7c5"},
    {"D50", 637, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5c7c5g1f3c5d4f3d4e6e5d4b5a7a6d1a4"},
    {"D66", 634, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5c7c6g1f3f8e7e2e3b8d7a1c1e8g8f1d3d5c4d3c4b7b5"},
    {"D53", 649, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7"},
    {"D63", 635, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3b8d7g1f3e8g8a1c1h7h6g5h4c7c5"},
    {"D66", 626, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3e8g8g1f3b8d7a1c1c7c6f1d3"},
    {"D67", 628, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3e8g8g1f3b8d7a1c1c7c6f1d3d5c4d3c4f6d5g5e7d8e7c3e4"},
    {"D67", 635, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3e8g8g1f3b8d7a1c1c7c6f1d3d5c4d3c4f6d5g5e7d8e7e1g1"},
    {"D68", 636, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3e8g8g1f3b8d7a1c1c7c6f1d3d5c4d3c4f6d5g5e7d8e7e1g1d5c3c1c3e6e5"},
    {"D61", 631, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3e8g8g1f3b8d7d1c2"},
    {"D57", 597, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3e8g8g1f3h7h6g5h4f6e4h4e7d8e7c4d5e4c3b2c3e6d5d1b3f8d8c3c4c8e6"},
    {"D56", 599, "d2d4d7d5c2c4e7e6b1c3g8f6c1g5f8e7e2e3e8g8g1f3h7h6g5h4f6e4h4e7d8e7d1c2e4f6f1d3d5c4d3c4c7c5e1g1b8c6f1d1c8d7"},
    {"D36", 646, "d2d4d7d5c2c4e7e6b1c3g8f6c4d5e6d5c1g5c7c6e2e3f8e7f1d3b8d7g1e2e8g8e1g1f8e8d1c2"},
    {"D41", 637, "d2d4d7d5c2c4e7e6b1c3g8f6c4d5f6d5e2e4d5c3b2c3c7c5g1f3c5d4c3d4f8b4c1d2d8a5"},
    {"D35", 644, "d2d4d7d5c2c4e7e6b1c3g8f6e2e3f8e7c4d5e6d5f1d3e8g8g1f3c7c6"},
    {"D40", 637, "d2d4d7d5c2c4e7e6b1c3g8f6g1f3c7c5c1g5"},
    {"D41", 638, "d2d4d7d5c2c4e7e6b1c3g8f6g1f3c7c5c4d5f6d5e2e4d5c3b2c3c5d4c3d4f8b4c1d2b4d2d1d2e8g8f1b5"},
    {"D40", 637, "d2d4d7d5c2c4e7e6b1c3g8f6g1f3c7c5e2e3b8c6a2a3c5d4e3d4f8d6"},
    {"D40", 642, "d2d4d7d5c2c4e7e6b1c3g8f6g1f3c7c5e2e3b8c6f1d3f8d6e1g1e8g8"},
    {"D40", 639, "d2d4d7d5c2c4e7e6b1c3g8f6g1f3c7c5e2e3b8c6f1d3f8d6e1g1e8g8d1e2d8e7d4c5d6c5e3e4"},
    {"D37", 583, "d2d4d7d5c2c4e7e6b1c3g8f6g1f3f8e7c1f4e8g8e2e3c7c6"},
    {"D37", 593, "d2d4d7d5c2c4e7e6b1c3g8f6g1f3f8e7e2e3e8g8"},
    {"D30", 604, "d2d4d7d5c2c4e7e6g1f3c7c5"},
    {"D34", 605, "d2d4d7d5c2c4e7e6g1f3c7c5c4d5e6d5g2g3b8c6f1g2g8f6e1g1f8e7b1c3e8g8c1g5c8e6a1c1b7b6"},
    {"D31", 643, "d2d4d7d5c2c4e7e6g1f3c7c6b1c3d5c4a2a4f8b4e2e3b7b5c1d2d8b6"},
    {"D56", 596, "d2d4d7d5c2c4e7e6g1f3g8f6b1c3b8c6c1g5f8e7e2e3e8g8a1c1h7h6g5h4f6e4"},
    {"D35", 644, "d2d4d7d5c2c4e7e6g1f3g8f6b1c3b8c6c4d5e6d5c1g5f8e7e2e3"},
    {"D24", 723, "d2d4d7d5c2c4e7e6g1f3g8f6b1c3d5c4c1g5"},
    {"D53", 576, "d2d4d7d5c2c4e7e6g1f3g8f6b1c3d5c4c1g5f8e7"},
    {"D24", 723, "d2d4d7d5c2c4e7e6g1f3g8f6b1c3d5c4e2e4"},
    {"D68", 636, "d2d4d7d5c2c4e7e6g1f3g8f6b1c3f8e7c1g5e8g8e2e3b8d7a1c1c7c6f1d3d5c4d3c4f6d5g5e7d8e7e1g1d5c3c1c3e6e5d1b1"},
    {"D30", 591, "d2d4d7d5c2c4e7e6g1f3g8f6e2e3c7c6b1d2g7g6"},
    {"D06", 600, "d2d4d7d5c2c4g8f6"},
    {"D06", 600, "d2d4d7d5c2c4g8f6c4d5c7c6"},
    {"D00", 44, "d2d4d7d5d1d3"},
    {"D00", 199, "d2d4d7d5e2e3"},
    {"D00", 199, "d2d4d7d5e2e3g8f6"},
    {"D00", 200, "d2d4d7d5e2e3g8f6f1d3"},
    {"D00", 84, "d2d4d7d5e2e4"},
    {"D00", 84, "d2d4d7d5e2e4d5e4b1c3c7c5"},
    {"D00", 84, "d2d4d7d5e2e4d5e4b1c3c8f5"},
    {"D00", 85, "d2d4d7d5e2e4d5e4b1c3e7e5"},
    {"D00", 85, "d2d4d7d5e2e4d5e4b1c3e7e5c1e3"},
    {"D00", 85, "d2d4d7d5e2e4d5e4b1c3e7e5c3e4"},
    {"D00", 85, "d2d4d7d5e2e4d5e4b1c3e7e5d1h5"},
    {"D00", 85, "d2d4d7d5e2e4d5e4b1c3e7e5d4e5"},
    {"D00", 85, "d2d4d7d5e2e4d5e4b1c3e7e5g1e2"},
    {"D00", 84, "d2d4d7d5e2e4d5e4b1c3f7f5"},
    {"D00", 84, "d2d4d7d5e2e4d5e4b1c3g8f6"},
    {"D00", 84, "d2d4d7d5e2e4d5e4b1c3g8f6c1e3"},
    {"D00", 84, "d2d4d7d5e2e4d5e4b1c3g8f6c1g5"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3a7a6"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3b8c6"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3c7c5"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3c7c6"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3c8f5"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4e3"},
    {"D00", 675, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3"},
    {"D00", 676, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3d1f3"},
    {"D00", 682, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3g1f3c7c6"},
    {"D00", 679, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3g1f3c8f5"},
    {"D00", 680, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3g1f3c8g4"},
    {"D00", 681, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3g1f3c8g4h2h3g4f3d1f3c7c6c1e3"},
    {"D00", 683, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3g1f3e7e6"},
    {"D00", 677, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3g1f3g7g6"},
    {"D00", 678, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e4f3g1f3g7g6f1c4f8g7f3e5"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e7e5"},
    {"D00", 562, "d2d4d7d5e2e4d5e4b1c3g8f6f2f3e7e6"},
    {"D00", 84, "d2d4d7d5e2e4d5e4c1e3"},
    {"D00", 84, "d2d4d7d5e2e4d5e4f1c4"},
    {"D00", 84, "d2d4d7d5e2e4d5e4f2f3"},
    {"D00", 199, "d2d4d7d5f2f4"},
    {"D02", 207, "d2d4d7d5g1f3"},
    {"D02", 208, "d2d4d7d5g1f3b8c6"},
    {"D02", 207, "d2d4d7d5g1f3c7c5"},
    {"D02", 207, "d2d4d7d5g1f3c7c5g2g3c5d4f1g2"},
    {"D02", 203, "d2d4d7d5g1f3c7c6c1g5h7h6g5h4d8b6"},
    {"D02", 584, "d2d4d7d5g1f3c8f5c2c4e7e6b1c3c7c6"},
    {"D02", 212, "d2d4d7d5g1f3e7e6c1f4"},
    {"D02", 212, "d2d4d7d5g1f3e7e6c1f4g8f6"},
    {"D02", 213, "d2d4d7d5g1f3g8f6"},
    {"D02", 212, "d2d4d7d5g1f3g8f6c1f4"},
    {"D02", 212, "d2d4d7d5g1f3g8f6c1f4c7c5e2e3"},
    {"D03", 204, "d2d4d7d5g1f3g8f6c1g5"},
    {"D03", 204, "d2d4d7d5g1f3g8f6c1g5f6e4"},
    {"D03", 206, "d2d4d7d5g1f3g8f6c1g5g7g6"},
    {"D03", 206, "d2d4d7d5g1f3g8f6c1g5g7g6e2e3"},
    {"D02", 213, "d2d4d7d5g1f3g8f6c2c4b7b5"},
    {"D49", 660, "d2d4d7d5g1f3g8f6c2c4c7c6b1c3e7e6e2e3b8d7f1d3d5c4d3c4b7b5c4d3a7a6e3e4c6c5e4e5c5d4c3b5d7e5f3e5a6b5e1g1"},
    {"D45", 650, "d2d4d7d5g1f3g8f6c2c4c7c6b1c3e7e6e2e3f6e4f1d3f7f5"},
    {"D45", 655, "d2d4d7d5g1f3g8f6c2c4c7c6e2e3e7e6b1c3b8d7d1c2f8d6b2b3"},
    {"D65", 627, "d2d4d7d5g1f3g8f6c2c4e7e6b1c3f8e7c1g5e8g8e2e3b8d7a1c1c7c6d1c2a7a6c4d5"},
    {"D67", 633, "d2d4d7d5g1f3g8f6c2c4e7e6b1c3f8e7c1g5e8g8e2e3b8d7a1c1c7c6f1d3d5c4d3c4f6d5h2h4"},
    {"D60", 626, "d2d4d7d5g1f3g8f6c2c4e7e6b1c3f8e7c1g5e8g8e2e3b8d7d1b3"},
    {"D04", 214, "d2d4d7d5g1f3g8f6e2e3"},
    {"D04", 214, "d2d4d7d5g1f3g8f6e2e3c8f5"},
    {"D05", 214, "d2d4d7d5g1f3g8f6e2e3e7e6"},
    {"D05", 214, "d2d4d7d5g1f3g8f6e2e3e7e6b2b3"},
    {"D05", 214, "d2d4d7d5g1f3g8f6e2e3e7e6f1d3"},
    {"D05", 168, "d2d4d7d5g1f3g8f6e2e3e7e6f1d3f8d6e1g1e8g8b2b3b8d7c1b2"},
    {"D04", 214, "d2d4d7d5g1f3g8f6e2e3g7g6f1d3f8g7"},
    {"D02", 213, "d2d4d7d5g1f3g8f6g2g3"},
    {"D02", 213, "d2d4d7d5g1f3g8f6g2g3c7c6f1g2c8g4"},
    {"D11", 893, "d2d4d7d5g1f3g8f6g2g3c7c6f1g2c8g4e1g1b8d7c2c4"},
    {"D00", 199, "d2d4d7d5g2g4"},
    {"A41", 199, "d2d4d7d6"},
    {"A41", 907, "d2d4d7d6c2c4"},
    {"A41", 235, "d2d4d7d6c2c4e7e5"},
    {"A41", 235, "d2d4d7d6c2c4e7e5d4e5b8c6"},
    {"A41", 235, "d2d4d7d6c2c4e7e5d4e5c8e6"},
    {"A41", 392, "d2d4d7d6g1f3c8g4"},
    {"A41", 178, "d2d4d7d6g1f3c8g4c2c4b8d7d1b3a8b8"},
    {"A41", 199, "d2d4d7d6g1f3g7g6"},
    {"A41", 903, "d2d4d7d6g1f3g7g6c2c4f8g7e2e4c8g4"},
    {"A40", 89, "d2d4e7e5"},
    {"A40", 563, "d2d4e7e5d4d5"},
    {"A40", 563, "d2d4e7e5d4d5f8c5e2e4d8h4"},
    {"A40", 91, "d2d4e7e5d4e5b8c6g1f3d8e7"},
    {"A40", 92, "d2d4e7e5d4e5b8c6g1f3d8e7d1d5"},
    {"A40", 89, "d2d4e7e5d4e5b8c6g1f3f7f6"},
    {"A40", 89, "d2d4e7e5d4e5b8c6g1f3f8c5"},
    {"A40", 89, "d2d4e7e5d4e5b8c6g1f3g8e7"},
    {"A40", 90, "d2d4e7e5d4e5d7d6"},
    {"A40", 89, "d2d4e7e5d4e5d8h4"},
    {"A40", 89, "d2d4e7e5d4e5f7f6"},
    {"A40", 563, "d2d4e7e5e2e3"},
    {"A40", 563, "d2d4e7e5g1f3"},
    {"A40", 563, "d2d4e7e5g1f3e5e4"},
    {"A40", 563, "d2d4e7e5g1f3e5e4f3e5"},
    {"A40", 563, "d2d4e7e5g1f3e5e4f3g1"},
    {"A40", 288, "d2d4e7e6"},
    {"A40", 0, "d2d4e7e6c2c4b7b6"},
    {"D31", 586, "d2d4e7e6c2c4b7b6b1c3d7d5"},
    {"A40", 0, "d2d4e7e6c2c4b7b6e2e4c8b7f1d3b8c6"},
    {"A40", 264, "d2d4e7e6c2c4c7c5d4d5e6d5c4d5d7d6b1c3g7g6e2e4f8g7g1f3g8e7"},
    {"A40", 288, "d2d4e7e6c2c4e6e5"},
    {"A40", 233, "d2d4e7e6c2c4f8b4"},
    {"A40", 234, "d2d4e7e6c2c4f8b4b1c3"},
    {"E08", 526, "d2d4e7e6c2c4g8f6g1f3d7d5g2g3f8e7f1g2e8g8e1g1b8d7d1c2c7c6f1d1b7b6a2a4"},
    {"C00", 235, "d2d4e7e6e2e4d7d6"},
    {"A80", 94, "d2d4f7f5"},
    {"A80", 102, "d2d4f7f5b1c3"},
    {"A80", 210, "d2d4f7f5b1c3d7d5"},
    {"A80", 94, "d2d4f7f5b1c3d7d5e2e4"},
    {"A80", 102, "d2d4f7f5b1c3g8f6g2g4"},
    {"A80", 94, "d2d4f7f5c1f4e7e6g2g4"},
    {"A80", 95, "d2d4f7f5c1g5"},
    {"A84", 94, "d2d4f7f5c2c4"},
    {"A84", 111, "d2d4f7f5c2c4e7e6"},
    {"A84", 103, "d2d4f7f5c2c4e7e6b1c3"},
    {"A84", 111, "d2d4f7f5c2c4e7e6e2e4"},
    {"A90", 99, "d2d4f7f5c2c4e7e6g1f3g8f6g2g3c7c6f1g2d7d5e1g1f8d6"},
    {"A84", 94, "d2d4f7f5c2c4g7g6b1c3g8h6"},
    {"A84", 115, "d2d4f7f5c2c4g8f6"},
    {"A85", 115, "d2d4f7f5c2c4g8f6b1c3"},
    {"A84", 115, "d2d4f7f5c2c4g8f6b1c3d7d6g1f3b8c6"},
    {"A86", 104, "d2d4f7f5c2c4g8f6g2g3"},
    {"A90", 111, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2"},
    {"A90", 111, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8b4"},
    {"A91", 111, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8e7"},
    {"A92", 96, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8e7g1f3e8g8e1g1d7d5"},
    {"A95", 98, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8e7g1f3e8g8e1g1d7d5b1c3c7c6d1c2d8e8c1g5"},
    {"A93", 97, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8e7g1f3e8g8e1g1d7d5b2b3"},
    {"A97", 113, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8e7g1f3e8g8e1g1d7d6b1c3d8e8"},
    {"A92", 101, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8e7g1f3e8g8e1g1f6e4"},
    {"A91", 112, "d2d4f7f5c2c4g8f6g2g3e7e6f1g2f8e7g1h3"},
    {"A86", 114, "d2d4f7f5c2c4g8f6g2g3g7g6"},
    {"A80", 100, "d2d4f7f5d1d3"},
    {"A80", 100, "d2d4f7f5d1d3d7d5g2g4"},
    {"A80", 100, "d2d4f7f5d1d3d7d6g2g4"},
    {"A80", 100, "d2d4f7f5d1d3e7e6g2g4"},
    {"A80", 100, "d2d4f7f5d1d3g7g6g2g4"},
    {"A82", 105, "d2d4f7f5e2e4"},
    {"A82", 116, "d2d4f7f5e2e4f5e4"},
    {"A83", 105, "d2d4f7f5e2e4f5e4b1c3g8f6c1g5"},
    {"A83", 108, "d2d4f7f5e2e4f5e4b1c3g8f6c1g5b7b6"},
    {"A83", 110, "d2d4f7f5e2e4f5e4b1c3g8f6c1g5c7c6"},
    {"A83", 107, "d2d4f7f5e2e4f5e4b1c3g8f6c1g5g7g6f2f3"},
    {"A83", 106, "d2d4f7f5e2e4f5e4b1c3g8f6c1g5g7g6h2h4"},
    {"A82", 116, "d2d4f7f5e2e4f5e4b1c3g8f6f2f3"},
    {"A82", 109, "d2d4f7f5e2e4f5e4b1c3g8f6g2g4"},
    {"A82", 105, "d2d4f7f5e2e4f5e4b1d2"},
    {"A80", 94, "d2d4f7f5g1f3e7e5"},
    {"A80", 94, "d2d4f7f5g1f3g8f6c2c3"},
    {"A81", 94, "d2d4f7f5g2g3"},
    {"A81", 114, "d2d4f7f5g2g3g7g6f1g2f8g7g1h3"},
    {"A81", 94, "d2d4f7f5g2g3g8f6f1g2e7e6g1h3"},
    {"A81", 94, "d2d4f7f5g2g3g8f6f1g2g7g6"},
    {"A89", 114, "d2d4f7f5g2g3g8f6f1g2g7g6g1f3f8g7e1g1e8g8c2c4d7d6b1c3b8c6"},
    {"A88", 114, "d2d4f7f5g2g3g8f6f1g2g7g6g1f3f8g7e1g1e8g8c2c4d7d6b1c3c7c6"},
    {"A80", 94, "d2d4f7f5g2g4"},
    {"A80", 94, "d2d4f7f5g2g4e7e5"},
    {"A80", 94, "d2d4f7f5g2g4f5g4e2e4d7d5b1c3"},
    {"A80", 94, "d2d4f7f5h2h3"},
    {"A80", 94, "d2d4f7f5h2h3g8f6g2g4"},
    {"A40", 286, "d2d4g7g5"},
    {"A40", 199, "d2d4g7g6"},
    {"B06", 238, "d2d4g7g6b1c3f8g7e2e4c7c5d4d5d8a5"},
    {"A40", 238, "d2d4g7g6c2c4f8g7b1c3c7c5d4d5d7d6e2e4g7c3b2c3d8a5"},
    {"A40", 239, "d2d4g7g6c2c4f8g7b1c3c7c5d4d5d8a5"},
    {"A40", 239, "d2d4g7g6c2c4f8g7b1c3c7c5d4d5g7c3b2c3d8a5"},
    {"A40", 903, "d2d4g7g6c2c4f8g7b1c3c7c5d4d5g7c3b2c3f7f5"},
    {"A40", 238, "d2d4g7g6c2c4f8g7b1c3c7c5e2e3"},
    {"A41", 903, "d2d4g7g6c2c4f8g7b1c3d7d6"},
    {"A42", 903, "d2d4g7g6c2c4f8g7b1c3d7d6e2e4"},
    {"A42", 903, "d2d4g7g6c2c4f8g7b1c3d7d6e2e4b8c6"},
    {"A42", 903, "d2d4g7g6c2c4f8g7b1c3d7d6e2e4f7f5"},
    {"A40", 238, "d2d4g7g6c2c4f8g7e2e4c7c5d4d5d8a5"},
    {"A42", 238, "d2d4g7g6c2c4f8g7e2e4d7d6b1c3c7c5g1e2d8a5"},
    {"A42", 905, "d2d4g7g6c2c4f8g7e2e4d7d6c1e3g8f6f2f3"},
    {"A41", 903, "d2d4g7g6c2c4f8g7e2e4e7e5"},
    {"B06", 238, "d2d4g7g6e2e4f8g7b1c3c7c5d4d5"},
    {"D00", 209, "d2d4g7g6g1f3f8g7b1c3d7d5"},
    {"D02", 212, "d2d4g7g6g1f3f8g7c1f4c7c5c2c3c5d4c3d4d8a5"},
    {"A40", 761, "d2d4g7g6g1f3f8g7e2e3c7c5f1d3c5d4f3d4d8a5"},
    {"A40", 761, "d2d4g7g6g1f3f8g7e2e3c7c5f1d3d8a5"},
    {"A40", 239, "d2d4g7g6g1f3f8g7g2g3c7c5f1g2d8a5"},
    {"A40", 903, "d2d4g7g6h2h4g8f6h4h5"},
    {"A45", 409, "d2d4g8f6"},
    {"A45", 409, "d2d4g8f6b1c3c7c5"},
    {"A45", 208, "d2d4g8f6b1c3d7d5"},
    {"D01", 128, "d2d4g8f6b1c3d7d5c1g5"},
    {"D01", 128, "d2d4g8f6b1c3d7d5c1g5b8d7g1f3"},
    {"D01", 128, "d2d4g8f6b1c3d7d5c1g5b8d7g1f3g7g6"},
    {"D01", 128, "d2d4g8f6b1c3d7d5c1g5c8f5"},
    {"D01", 128, "d2d4g8f6b1c3d7d5c1g5c8f5f2f3"},
    {"D01", 128, "d2d4g8f6b1c3d7d5c1g5c8f5g5f6"},
    {"D01", 128, "d2d4g8f6b1c3d7d5c1g5f6e4"},
    {"A45", 44, "d2d4g8f6b1c3d7d5d1d3"},
    {"D00", 208, "d2d4g8f6b1c3d7d5e2e4"},
    {"A45", 409, "d2d4g8f6b1c3e7e5"},
    {"A45", 409, "d2d4g8f6b1d2e7e5"},
    {"A45", 416, "d2d4g8f6c1f4"},
    {"A45", 49, "d2d4g8f6c1g5"},
    {"A45", 50, "d2d4g8f6c1g5c7c5d4d5d8b6b1c3"},
    {"A45", 52, "d2d4g8f6c1g5e7e6"},
    {"A45", 52, "d2d4g8f6c1g5e7e6e2e4"},
    {"A45", 49, "d2d4g8f6c1g5f6e4g5f4g7g5"},
    {"A45", 51, "d2d4g8f6c1g5f6e4g5h4"},
    {"A45", 49, "d2d4g8f6c1g5f6e4h2h4"},
    {"A45", 49, "d2d4g8f6c1g5f6e4h2h4e4g5h4g5e7e5"},
    {"A50", 414, "d2d4g8f6c2c4"},
    {"A50", 414, "d2d4g8f6c2c4b7b5"},
    {"A50", 543, "d2d4g8f6c2c4b7b6"},
    {"A50", 537, "d2d4g8f6c2c4b8c6"},
    {"A50", 537, "d2d4g8f6c2c4b8c6d4d5c6e5f2f4"},
    {"A56", 264, "d2d4g8f6c2c4c7c5"},
    {"A56", 264, "d2d4g8f6c2c4c7c5d4c5e7e6"},
    {"A57", 80, "d2d4g8f6c2c4c7c5d4d5b7b5"},
    {"A57", 559, "d2d4g8f6c2c4c7c5d4d5b7b5a2a4"},
    {"A57", 559, "d2d4g8f6c2c4c7c5d4d5b7b5b1d2"},
    {"A57", 560, "d2d4g8f6c2c4c7c5d4d5b7b5c1g5"},
    {"A57", 670, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6"},
    {"A57", 83, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b1c3"},
    {"A57", 81, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b1c3a6b5e2e4b5b4c3b5d7d6f1c4"},
    {"A58", 673, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b5a6"},
    {"A58", 80, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b5a6c8a6b1c3d7d6g1f3g7g6f3d2"},
    {"A58", 82, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b5a6c8a6b1c3d7d6g1f3g7g6g2g3"},
    {"A59", 80, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b5a6g7g6b1c3c8a6e2e4a6f1e1f1d7d6g2g3"},
    {"A59", 671, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b5a6g7g6b1c3c8a6g1f3d7d6e2e4a6f1e1f1f8g7g2g3e8g8f1g2"},
    {"A58", 672, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6b5a6g7g6b1c3c8a6g2g3d7d6f1g2f8g7g1f3"},
    {"A57", 674, "d2d4g8f6c2c4c7c5d4d5b7b5c4b5a7a6e2e3"},
    {"A57", 559, "d2d4g8f6c2c4c7c5d4d5b7b5e2e4"},
    {"A57", 559, "d2d4g8f6c2c4c7c5d4d5b7b5f2f3"},
    {"A57", 561, "d2d4g8f6c2c4c7c5d4d5b7b5g1f3"},
    {"A57", 80, "d2d4g8f6c2c4c7c5d4d5b7b5g2g4"},
    {"A56", 275, "d2d4g8f6c2c4c7c5d4d5d7d6"},
    {"A56", 278, "d2d4g8f6c2c4c7c5d4d5e7e5"},
    {"A60", 276, "d2d4g8f6c2c4c7c5d4d5e7e6"},
    {"A65", 271, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4"},
    {"A66", 267, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6f2f4f8g7e4e5"},
    {"A67", 269, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6f2f4f8g7f1b5"},
    {"A68", 265, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6f2f4f8g7g1f3e8g8"},
    {"A69", 266, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6f2f4f8g7g1f3e8g8f1e2a7a6a2a4f8e8f3d2"},
    {"A69", 266, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6f2f4f8g7g1f3e8g8f1e2b8d7e1g1f8e8"},
    {"A69", 266, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6f2f4f8g7g1f3e8g8f1e2f8e8"},
    {"A72", 273, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6g1f3f8g7f1e2e8g8"},
    {"A73", 274, "d2d4g8f6c2c4c7c5d4d5e7e6b1c3e6d5c4d5d7d6e2e4g7g6g1f3f8g7f1e2e8g8e1g1"},
    {"A56", 294, "d2d4g8f6c2c4c7c5e2e3g7g6b1c3f8g7g1f3e8g8f1e2c5d4e3d4d7d5e1g1b8c6"},
    {"A31", 32, "d2d4g8f6c2c4c7c5g1f3c5d4f3d4e7e5d4b5d7d5"},
    {"A50", 880, "d2d4g8f6c2c4c7c6"},
    {"A53", 907, "d2d4g8f6c2c4d7d6"},
    {"A55", 912, "d2d4g8f6c2c4d7d6b1c3b8d7e2e4e7e5g1f3"},
    {"E94", 933, "d2d4g8f6c2c4d7d6b1c3b8d7e2e4e7e5g1f3g7g6f1e2f8g7e1g1e8g8"},
    {"A53", 913, "d2d4g8f6c2c4d7d6b1c3c7c6"},
    {"A53", 908, "d2d4g8f6c2c4d7d6b1c3c8f5"},
    {"A53", 908, "d2d4g8f6c2c4d7d6b1c3c8f5e2e4"},
    {"A53", 910, "d2d4g8f6c2c4d7d6b1c3c8f5f2f3"},
    {"A53", 909, "d2d4g8f6c2c4d7d6b1c3c8f5g2g3"},
    {"A54", 907, "d2d4g8f6c2c4d7d6b1c3e7e5"},
    {"A54", 911, "d2d4g8f6c2c4d7d6b1c3e7e5g1f3"},
    {"A53", 913, "d2d4g8f6c2c4d7d6g1f3c7c6"},
    {"A54", 907, "d2d4g8f6c2c4d7d6g1f3c8g4"},
    {"A53", 907, "d2d4g8f6c2c4d7d6g2g4"},
    {"A51", 411, "d2d4g8f6c2c4e7e5"},
    {"A51", 411, "d2d4g8f6c2c4e7e5d4e5"},
    {"A51", 411, "d2d4g8f6c2c4e7e5d4e5f6e4"},
    {"A51", 411, "d2d4g8f6c2c4e7e5d4e5f6e4a2a3"},
    {"A51", 411, "d2d4g8f6c2c4e7e5d4e5f6e4d1c2"},
    {"A52", 412, "d2d4g8f6c2c4e7e5d4e5f6g4"},
    {"A52", 412, "d2d4g8f6c2c4e7e5d4e5f6g4c1f4"},
    {"A52", 412, "d2d4g8f6c2c4e7e5d4e5f6g4e2e4"},
    {"A52", 412, "d2d4g8f6c2c4e7e5d4e5f6g4e2e4d7d6"},
    {"A52", 412, "d2d4g8f6c2c4e7e5d4e5f6g4e2e4g4e5"},
    {"A52", 412, "d2d4g8f6c2c4e7e5d4e5f6g4g1f3"},
    {"D34", 385, "d2d4g8f6c2c4e7e6b1c3c7c5g1f3d7d5c4d5e6d5g2g3b8c6f1g2f8e7e1g1e8g8c1g5c8e6a1c1c5c4"},
    {"D54", 624, "d2d4g8f6c2c4e7e6b1c3d7d5c1g5f8e7e2e3e8g8a1c1"},
    {"D63", 626, "d2d4g8f6c2c4e7e6b1c3d7d5c1g5f8e7e2e3e8g8g1f3b8d7a1c1b7b6c4d5e6d5f1d3"},
    {"D53", 596, "d2d4g8f6c2c4e7e6b1c3d7d5c1g5f8e7e2e3f6e4"},
    {"D57", 597, "d2d4g8f6c2c4e7e6b1c3d7d5c1g5f8e7e2e3h7h6g5h4e8g8g1f3f6e4h4e7d8e7c4d5e4c3b2c3e6d5d1b3e7d6"},
    {"D35", 644, "d2d4g8f6c2c4e7e6b1c3d7d5c4d5"},
    {"D35", 648, "d2d4g8f6c2c4e7e6b1c3d7d5c4d5e6d5c1g5"},
    {"D36", 646, "d2d4g8f6c2c4e7e6b1c3d7d5c4d5e6d5c1g5c7c6d1c2"},
    {"D36", 646, "d2d4g8f6c2c4e7e6b1c3d7d5c4d5e6d5c1g5c7c6e2e3f8e7f1d3b8d7g1e2e8g8e1g1h7h6g5h4f8e8d1c2"},
    {"D35", 647, "d2d4g8f6c2c4e7e6b1c3d7d5c4d5e6d5c1g5f8e7e2e3e8g8f1d3b8d7d1c2f8e8g1e2d7f8e1c1"},
    {"D37", 582, "d2d4g8f6c2c4e7e6b1c3d7d5g1f3f8e7c1f4e8g8e2e3b8d7c4c5"},
    {"D64", 627, "d2d4g8f6c2c4e7e6b1c3d7d5g1f3f8e7c1g5e8g8e2e3b8d7a1c1c7c6a2a3a7a6d1c2"},
    {"E20", 343, "d2d4g8f6c2c4e7e6b1c3f8b4"},
    {"E24", 344, "d2d4g8f6c2c4e7e6b1c3f8b4a2a3"},
    {"E26", 348, "d2d4g8f6c2c4e7e6b1c3f8b4a2a3b4c3b2c3c7c5e2e3b7b6"},
    {"E30", 362, "d2d4g8f6c2c4e7e6b1c3f8b4c1g5"},
    {"E22", 353, "d2d4g8f6c2c4e7e6b1c3f8b4d1b3"},
    {"E32", 356, "d2d4g8f6c2c4e7e6b1c3f8b4d1c2"},
    {"E33", 361, "d2d4g8f6c2c4e7e6b1c3f8b4d1c2b8c6"},
    {"E38", 357, "d2d4g8f6c2c4e7e6b1c3f8b4d1c2c7c5"},
    {"E34", 358, "d2d4g8f6c2c4e7e6b1c3f8b4d1c2d7d5"},
    {"E37", 360, "d2d4g8f6c2c4e7e6b1c3f8b4d1c2d7d5a2a3b4c3c2c3f6e4c3c2c7c5"},
    {"E32", 359, "d2d4g8f6c2c4e7e6b1c3f8b4d1c2e8g8a2a3b4c3c2c3b7b6"},
    {"E38", 357, "d2d4g8f6c2c4e7e6b1c3f8b4d1c2e8g8e2e3d7d5g1f3c7c5"},
    {"E20", 343, "d2d4g8f6c2c4e7e6b1c3f8b4d1d3"},
    {"E40", 368, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3"},
    {"E43", 366, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3b7b6"},
    {"E52", 363, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3b7b6f1d3c8b7g1f3e8g8e1g1d7d5"},
    {"E45", 367, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3b7b6g1e2c8a6"},
    {"E40", 370, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3b8c6"},
    {"E41", 368, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3c7c5"},
    {"E29", 344, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3c7c5f1d3b8c6a2a3b4c3b2c3e8g8"},
    {"E29", 346, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3c7c5f1d3b8c6a2a3b4c3b2c3e8g8g1e2b7b6e3e4f6e8"},
    {"E41", 371, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3c7c5f1d3b8c6g1f3b4c3b2c3d7d6"},
    {"E42", 369, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3c7c5g1e2"},
    {"E46", 363, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8"},
    {"E28", 344, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8a2a3b4c3b2c3"},
    {"E43", 366, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8f1d3c7c5g1f3b7b6e1g1c8b7c3a4d8e7"},
    {"E48", 364, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8f1d3d7d5"},
    {"E49", 365, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8f1d3d7d5a2a3b4c3b2c3"},
    {"E48", 355, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8f1d3d7d5g1f3b8c6e1g1"},
    {"E46", 350, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8g1e2"},
    {"E46", 352, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3e8g8g1e2d7d5a2a3b4d6"},
    {"E43", 366, "d2d4g8f6c2c4e7e6b1c3f8b4e2e3f6e4d1c2f7f5g1f3b7b6f1d3c8b7"},
    {"E20", 343, "d2d4g8f6c2c4e7e6b1c3f8b4e2e4"},
    {"E20", 349, "d2d4g8f6c2c4e7e6b1c3f8b4f2f3"},
    {"E25", 344, "d2d4g8f6c2c4e7e6b1c3f8b4f2f3d7d5a2a3b4c3b2c3c7c5c4d5"},
    {"E25", 347, "d2d4g8f6c2c4e7e6b1c3f8b4f2f3d7d5a2a3b4c3b2c3c7c5c4d5f6d5d4c5"},
    {"E24", 345, "d2d4g8f6c2c4e7e6b1c3f8b4f2f3d7d5a2a3b4c3b2c3c7c5e2e3e8g8c4d5f6d5"},
    {"E21", 354, "d2d4g8f6c2c4e7e6b1c3f8b4g1f3"},
    {"E43", 366, "d2d4g8f6c2c4e7e6b1c3f8b4g1f3b4c3b2c3b7b6e2e3c8b7f1d3e8g8e1g1"},
    {"E43", 366, "d2d4g8f6c2c4e7e6b1c3f8b4g1f3b7b6e2e3f6e4d1c2"},
    {"E20", 351, "d2d4g8f6c2c4e7e6b1c3f8b4g1f3c7c5g2g3c5d4f3d4e8g8f1g2d7d5c4d5f6d5"},
    {"E20", 351, "d2d4g8f6c2c4e7e6b1c3f8b4g1f3c7c5g2g3e8g8f1g2"},
    {"E20", 351, "d2d4g8f6c2c4e7e6b1c3f8b4g2g3"},
    {"E00", 414, "d2d4g8f6c2c4e7e6c1g5"},
    {"E00", 414, "d2d4g8f6c2c4e7e6d1b3"},
    {"E10", 414, "d2d4g8f6c2c4e7e6g1f3"},
    {"E10", 414, "d2d4g8f6c2c4e7e6g1f3a7a6"},
    {"E12", 543, "d2d4g8f6c2c4e7e6g1f3b7b6"},
    {"E12", 552, "d2d4g8f6c2c4e7e6g1f3b7b6a2a3"},
    {"E12", 547, "d2d4g8f6c2c4e7e6g1f3b7b6a2a3c8b7b1c3"},
    {"E12", 548, "d2d4g8f6c2c4e7e6g1f3b7b6a2a3c8b7b1c3d7d5"},
    {"E12", 549, "d2d4g8f6c2c4e7e6g1f3b7b6a2a3c8b7b1c3d7d5c4d5e6d5"},
    {"E12", 550, "d2d4g8f6c2c4e7e6g1f3b7b6a2a3c8b7b1c3d7d5c4d5f6d5"},
    {"E12", 546, "d2d4g8f6c2c4e7e6g1f3b7b6b1c3"},
    {"E12", 547, "d2d4g8f6c2c4e7e6g1f3b7b6b1c3c8b7a2a3d7d5c4d5f6d5e2e4"},
    {"D55", 576, "d2d4g8f6c2c4e7e6g1f3b7b6b1c3d7d5c4d5e6d5c1g5f8e7e2e3e8g8f1d3c8b7f3e5"},
    {"E12", 543, "d2d4g8f6c2c4e7e6g1f3b7b6c1f4"},
    {"E14", 558, "d2d4g8f6c2c4e7e6g1f3b7b6e2e3"},
    {"E14", 558, "d2d4g8f6c2c4e7e6g1f3b7b6e2e3c8b7"},
    {"E14", 544, "d2d4g8f6c2c4e7e6g1f3b7b6e2e3c8b7f1d3c7c5e1g1f8e7b2b3e8g8c1b2c5d4f3d4"},
    {"E15", 553, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3"},
    {"E15", 555, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8a6"},
    {"E15", 553, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7"},
    {"E15", 554, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7f1g2c7c5"},
    {"E15", 556, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7f1g2c7c5d4d5e6d5f3h4"},
    {"E16", 545, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7f1g2f8b4"},
    {"E11", 279, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7f1g2f8b4c1d2b4d2d1d2e8g8b1c3f6e4d2c2e4c3f3g5"},
    {"E17", 551, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7f1g2f8e7b1c3f6e4c1d2"},
    {"E17", 557, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7f1g2f8e7e1g1"},
    {"E17", 553, "d2d4g8f6c2c4e7e6g1f3b7b6g2g3c8b7f1g2f8e7e1g1e8g8f1e1"},
    {"E10", 86, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5b7b5"},
    {"E10", 87, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5b7b5c1g5e6d5c4d5h7h6"},
    {"E10", 684, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5b7b5d5e6f7e6c4b5d7d5"},
    {"A61", 264, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5e6d5c4d5d7d6b1c3g7g6"},
    {"A61", 270, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5e6d5c4d5d7d6b1c3g7g6c1g5"},
    {"A70", 273, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5e6d5c4d5d7d6b1c3g7g6e2e4"},
    {"A61", 268, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5e6d5c4d5d7d6b1c3g7g6f3d2"},
    {"A61", 272, "d2d4g8f6c2c4e7e6g1f3c7c5d4d5e6d5c4d5d7d6b1c3g7g6g2g3"},
    {"D37", 593, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3"},
    {"D37", 593, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3b8d7"},
    {"D35", 645, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3b8d7c4d5e6d5c1f4"},
    {"D35", 648, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3b8d7c4d5e6d5c1g5c7c6e2e3f8e7"},
    {"D36", 646, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3b8d7c4d5e6d5c1g5c7c6e2e3f8e7d1c2"},
    {"D36", 646, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3b8d7c4d5e6d5c1g5c7c6e2e3f8e7f1d3d7f8d1c2"},
    {"D36", 646, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3b8d7c4d5e6d5c1g5c7c6e2e3f8e7f1d3e8g8d1c2"},
    {"D40", 637, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3c7c5"},
    {"D42", 640, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3c7c5c4d5f6d5e2e3b8c6f1d3"},
    {"D41", 641, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3c7c5c4d5f6d5e2e4"},
    {"D44", 653, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3c7c6c1g5d5c4e2e4b7b5e4e5h7h6g5h4g7g5f3g5f6d5"},
    {"D44", 653, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3c7c6c1g5d5c4e2e4b7b5e4e5h7h6g5h4g7g5f3g5h6g5h4g5b8d7d1f3"},
    {"D37", 593, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3d5c4"},
    {"D37", 595, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3d5c4e2e3"},
    {"D38", 601, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8b4"},
    {"D39", 603, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8b4c1g5d5c4"},
    {"D38", 602, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8b4d1a4"},
    {"D37", 579, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1f4"},
    {"D37", 582, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1f4e8g8e2e3b8d7"},
    {"D37", 581, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1f4e8g8e2e3c7c5d4c5e7c5"},
    {"D55", 649, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3"},
    {"D60", 626, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3b8d7"},
    {"D63", 635, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3b8d7a1c1"},
    {"D63", 632, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3b8d7a1c1a7a6"},
    {"D64", 627, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3b8d7a1c1c7c6d1c2"},
    {"D68", 636, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3b8d7a1c1c7c6f1d3d5c4d3c4f6d5g5e7d8e7e1g1d5c3c1c3e6e5d1c2"},
    {"D62", 631, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3b8d7d1c2c7c5c4d5"},
    {"D60", 629, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3b8d7f1d3"},
    {"D55", 624, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5e8g8e2e3h7h6"},
    {"D55", 625, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5h7h6g5h4e8g8e2e3"},
    {"D58", 606, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5h7h6g5h4e8g8e2e3b7b6"},
    {"D56", 596, "d2d4g8f6c2c4e7e6g1f3d7d5b1c3f8e7c1g5h7h6g5h4e8g8e2e3f6e4h4e7d8e7d1c2"},
    {"D30", 576, "d2d4g8f6c2c4e7e6g1f3d7d5c1g5"},
    {"D30", 594, "d2d4g8f6c2c4e7e6g1f3d7d5c1g5f8b4"},
    {"D30", 589, "d2d4g8f6c2c4e7e6g1f3d7d5c1g5h7h6"},
    {"E14", 543, "d2d4g8f6c2c4e7e6g1f3d7d5e2e3b7b6b1c3c8b7"},
    {"D35", 644, "d2d4g8f6c2c4e7e6g1f3d7d5e2e3b7b6b1c3f8d6c4d5e6d5"},
    {"E14", 543, "d2d4g8f6c2c4e7e6g1f3d7d5e2e3b7b6b1c3f8d6f1d3"},
    {"D32", 604, "d2d4g8f6c2c4e7e6g1f3d7d5e2e3c7c5c4d5e6d5b1c3a7a6f1e2b8c6"},
    {"E14", 543, "d2d4g8f6c2c4e7e6g1f3d7d5e2e3f8e7b1c3e8g8b2b3b7b6"},
    {"E14", 543, "d2d4g8f6c2c4e7e6g1f3d7d5e2e3f8e7b2b3e8g8c1b2b7b6b1d2c8b7f1d3"},
    {"E14", 543, "d2d4g8f6c2c4e7e6g1f3d7d5e2e3f8e7b2b3e8g8f1d3b7b6"},
    {"E04", 530, "d2d4g8f6c2c4e7e6g1f3d7d5g2g3c7c6f1g2d5c4"},
    {"E11", 284, "d2d4g8f6c2c4e7e6g1f3d7d5g2g3f8b4c1d2b4e7f1g2e8g8e1g1c7c6d1c2b8d7d2f4b7b6b1d2"},
    {"E06", 526, "d2d4g8f6c2c4e7e6g1f3d7d5g2g3f8b4c1d2b4e7f1g2e8g8e1g1c7c6d2f4b7b6"},
    {"E09", 528, "d2d4g8f6c2c4e7e6g1f3d7d5g2g3f8e7f1g2e8g8e1g1b8d7d1c2c7c6b1d2"},
    {"E09", 528, "d2d4g8f6c2c4e7e6g1f3d7d5g2g3f8e7f1g2e8g8e1g1b8d7d1c2c7c6c1f4b7b6b1d2c8b7e2e4d5e4d2e4f6e4c2e4"},
    {"E09", 528, "d2d4g8f6c2c4e7e6g1f3d7d5g2g3f8e7f1g2e8g8e1g1c7c6d1c2b7b6b1d2c8b7e2e4b8d7"},
    {"E05", 530, "d2d4g8f6c2c4e7e6g1f3d7d5g2g3f8e7f1g2e8g8e1g1d5c4"},
    {"E10", 414, "d2d4g8f6c2c4e7e6g1f3f6e4"},
    {"E11", 279, "d2d4g8f6c2c4e7e6g1f3f8b4"},
    {"E21", 354, "d2d4g8f6c2c4e7e6g1f3f8b4b1c3c7c5d4d5b7b5"},
    {"E11", 281, "d2d4g8f6c2c4e7e6g1f3f8b4b1d2"},
    {"E14", 543, "d2d4g8f6c2c4e7e6g1f3f8b4b1d2b7b6a2a3b4d2d1d2c8b7e2e3"},
    {"E14", 543, "d2d4g8f6c2c4e7e6g1f3f8b4b1d2b7b6e2e3c8b7"},
    {"E11", 283, "d2d4g8f6c2c4e7e6g1f3f8b4c1d2a7a5"},
    {"E16", 543, "d2d4g8f6c2c4e7e6g1f3f8b4c1d2a7a5g2g3b7b6f1g2c8b7"},
    {"E11", 285, "d2d4g8f6c2c4e7e6g1f3f8b4c1d2b4d2"},
    {"E11", 284, "d2d4g8f6c2c4e7e6g1f3f8b4c1d2b4e7"},
    {"E11", 279, "d2d4g8f6c2c4e7e6g1f3f8b4c1d2b8c6"},
    {"E11", 280, "d2d4g8f6c2c4e7e6g1f3f8b4c1d2c7c5"},
    {"E11", 282, "d2d4g8f6c2c4e7e6g1f3f8b4c1d2d8e7"},
    {"E11", 279, "d2d4g8f6c2c4e7e6g1f3f8b4f3d2"},
    {"E00", 525, "d2d4g8f6c2c4e7e6g2g3"},
    {"A62", 272, "d2d4g8f6c2c4e7e6g2g3c7c5d4d5e6d5c4d5d7d6b1c3g7g6f1g2f8g7g1f3e8g8"},
    {"E00", 525, "d2d4g8f6c2c4e7e6g2g3d7d5"},
    {"E01", 530, "d2d4g8f6c2c4e7e6g2g3d7d5f1g2"},
    {"E01", 529, "d2d4g8f6c2c4e7e6g2g3d7d5f1g2c7c5g1f3b8c6"},
    {"E02", 530, "d2d4g8f6c2c4e7e6g2g3d7d5f1g2d5c4"},
    {"E03", 531, "d2d4g8f6c2c4e7e6g2g3d7d5f1g2d5c4d1a4b8d7a4c4a7a6c4c2"},
    {"E06", 526, "d2d4g8f6c2c4e7e6g2g3d7d5f1g2f8e7g1f3"},
    {"E07", 527, "d2d4g8f6c2c4e7e6g2g3d7d5f1g2f8e7g1f3e8g8e1g1b8d7b1c3c7c6d1d3"},
    {"E00", 525, "d2d4g8f6c2c4e7e6g2g3e6e5"},
    {"E11", 284, "d2d4g8f6c2c4e7e6g2g3f8b4c1d2b4e7f1g2d7d5g1f3"},
    {"E08", 526, "d2d4g8f6c2c4e7e6g2g3f8e7f1g2d7d5g1f3e8g8e1g1b8d7d1c2c7c6b2b3b7b6f1d1c8b7b1c3b6b5"},
    {"E00", 414, "d2d4g8f6c2c4e7e6g2g4"},
    {"A50", 414, "d2d4g8f6c2c4g7g5"},
    {"E60", 414, "d2d4g8f6c2c4g7g6"},
    {"E61", 914, "d2d4g8f6c2c4g7g6b1c3"},
    {"D80", 289, "d2d4g8f6c2c4g7g6b1c3d7d5"},
    {"D82", 290, "d2d4g8f6c2c4g7g6b1c3d7d5c1f4"},
    {"D80", 311, "d2d4g8f6c2c4g7g6b1c3d7d5c1g5"},
    {"D85", 299, "d2d4g8f6c2c4g7g6b1c3d7d5c4d5f6d5"},
    {"D86", 302, "d2d4g8f6c2c4g7g6b1c3d7d5c4d5f6d5e2e4d5c3b2c3f8g7f1c4"},
    {"D88", 301, "d2d4g8f6c2c4g7g6b1c3d7d5c4d5f6d5e2e4d5c3b2c3f8g7f1c4c7c5g1e2b8c6c1e3e8g8e1g1c5d4c3d4"},
    {"D89", 301, "d2d4g8f6c2c4g7g6b1c3d7d5c4d5f6d5e2e4d5c3b2c3f8g7f1c4c7c5g1e2b8c6c1e3e8g8e1g1c8g4f2f3c6a5c4d3c5d4c3d4g4e6"},
    {"D87", 301, "d2d4g8f6c2c4g7g6b1c3d7d5c4d5f6d5e2e4d5c3b2c3f8g7f1c4c7c5g1e2e8g8"},
    {"D86", 300, "d2d4g8f6c2c4g7g6b1c3d7d5c4d5f6d5e2e4d5c3b2c3f8g7f1c4e8g8g1e2d8d7"},
    {"D81", 303, "d2d4g8f6c2c4g7g6b1c3d7d5d1b3"},
    {"D80", 289, "d2d4g8f6c2c4g7g6b1c3d7d5f2f3"},
    {"D90", 294, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3"},
    {"D90", 294, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7"},
    {"D93", 295, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7c1f4e8g8e2e3"},
    {"D96", 303, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3"},
    {"D97", 309, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3d5c4b3c4e8g8e2e4a7a6"},
    {"D97", 306, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3d5c4b3c4e8g8e2e4b7b6"},
    {"D97", 307, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3d5c4b3c4e8g8e2e4b8a6"},
    {"D97", 304, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3d5c4b3c4e8g8e2e4b8c6"},
    {"D98", 308, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3d5c4b3c4e8g8e2e4c8g4"},
    {"D99", 310, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3d5c4b3c4e8g8e2e4c8g4c1e3f6d7c4b3c7c5"},
    {"D98", 305, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7d1b3d5c4b3c4e8g8e2e4c8g4c1e3f6d7f1e2d7b6c4d3b8c6e1c1"},
    {"D94", 292, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7e2e3e8g8b2b4"},
    {"D94", 293, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7e2e3e8g8c1d2"},
    {"D95", 296, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7e2e3e8g8d1b3"},
    {"D95", 291, "d2d4g8f6c2c4g7g6b1c3d7d5g1f3f8g7e2e3e8g8d1b3e7e6"},
    {"D80", 289, "d2d4g8f6c2c4g7g6b1c3d7d5g2g4"},
    {"D80", 289, "d2d4g8f6c2c4g7g6b1c3d7d5h2h4"},
    {"E70", 938, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4"},
    {"E70", 938, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6"},
    {"E73", 917, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f1e2e8g8c1g5"},
    {"E75", 918, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f1e2e8g8c1g5c7c5d4d5e7e6"},
    {"E77", 915, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f1e2e8g8f2f4"},
    {"E80", 919, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3"},
    {"E85", 921, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1e3e7e5"},
    {"E87", 920, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1e3e7e5d4d5"},
    {"E87", 921, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1e3e7e5d4d5f6h5d1d2d8h4g2g3h5g3d2f2g3f1f2h4f1e3e1e2e3c4"},
    {"E89", 920, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1e3e7e5g1e2c7c6d4d5c6d5"},
    {"A65", 271, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1g5c7c5d4d5"},
    {"E81", 914, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1g5c7c5d4d5e7e6d1d2e6d5c3d5"},
    {"E81", 914, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1g5c7c5d4d5e7e6d1d2h7h6g5h6"},
    {"E81", 914, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8c1g5c7c5d4d5h7h6g5f4"},
    {"A65", 271, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f3e8g8g1e2c7c5d4d5e7e6e2g3e6d5c4d5"},
    {"E76", 915, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f4"},
    {"E79", 916, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6f2f4e8g8g1f3c7c5f1e2c5d4f3d4b8c6c1e3"},
    {"E90", 922, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8c1e3"},
    {"E91", 933, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2"},
    {"E92", 936, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2e7e5c1e3"},
    {"E92", 924, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2e7e5d4d5"},
    {"E93", 925, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2e7e5d4d5b8d7c1g5h7h6g5h4g6g5h4g3f6h5h2h4"},
    {"E92", 941, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2e7e5d4e5"},
    {"E97", 934, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2e7e5e1g1b8c6"},
    {"E97", 937, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2e7e5e1g1b8c6d4d5c6e7b2b4"},
    {"E98", 935, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6g1f3e8g8f1e2e7e5e1g1b8c6d4d5c6e7f3e1"},
    {"E71", 923, "d2d4g8f6c2c4g7g6b1c3f8g7e2e4d7d6h2h3"},
    {"E61", 926, "d2d4g8f6c2c4g7g6b1c3f8g7g1f3d7d6c1g5"},
    {"E62", 927, "d2d4g8f6c2c4g7g6b1c3f8g7g1f3d7d6g2g3"},
    {"E62", 929, "d2d4g8f6c2c4g7g6b1c3f8g7g1f3d7d6g2g3e8g8f1g2b8c6e1g1c8g4"},
    {"E61", 939, "d2d4g8f6c2c4g7g6b1c3f8g7g1f3e8g8e2e3d7d6f1e2"},
    {"E61", 940, "d2d4g8f6c2c4g7g6b1c3f8g7g1f3e8g8e2e3d7d6f1e2b8d7e1g1e7e5d4e5d6e5"},
    {"D75", 541, "d2d4g8f6c2c4g7g6b1c3f8g7g1f3e8g8g2g3d7d5c4d5f6d5f1g2c7c5e1g1"},
    {"E60", 199, "d2d4g8f6c2c4g7g6d1c2"},
    {"E60", 414, "d2d4g8f6c2c4g7g6d4d5"},
    {"E60", 414, "d2d4g8f6c2c4g7g6d4d5b7b5"},
    {"E60", 414, "d2d4g8f6c2c4g7g6f2f3"},
    {"A65", 271, "d2d4g8f6c2c4g7g6f2f3c7c5d4d5d7d6e2e4f8g7b1c3e7e6c1e3e8g8d1d2e6d5c4d5"},
    {"D70", 539, "d2d4g8f6c2c4g7g6f2f3d7d5"},
    {"E60", 414, "d2d4g8f6c2c4g7g6f2f3e7e5"},
    {"D70", 538, "d2d4g8f6c2c4g7g6g1f3d7d5"},
    {"E60", 914, "d2d4g8f6c2c4g7g6g1f3f8g7b2b4"},
    {"E60", 927, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3"},
    {"E64", 930, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3d7d6f1g2e8g8e1g1b8d7b1c3a7a6"},
    {"D78", 540, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3e8g8f1g2c7c6e1g1d7d5"},
    {"D79", 541, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3e8g8f1g2c7c6e1g1d7d5c4d5c6d5"},
    {"D74", 541, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3e8g8f1g2d7d5c4d5f6d5e1g1"},
    {"E63", 928, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3e8g8f1g2d7d6e1g1b8c6b1c3a7a6"},
    {"E68", 931, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3e8g8f1g2d7d6e1g1b8d7b1c3e7e5e2e4"},
    {"E65", 932, "d2d4g8f6c2c4g7g6g1f3f8g7g2g3e8g8f1g2d7d6e1g1c7c5b1c3"},
    {"E60", 927, "d2d4g8f6c2c4g7g6g2g3"},
    {"D70", 538, "d2d4g8f6c2c4g7g6g2g3d7d5"},
    {"D79", 541, "d2d4g8f6c2c4g7g6g2g3d7d5f1g2f8g7g1f3e8g8e1g1c7c6c4d5c6d5f3e5c8f5"},
    {"D79", 541, "d2d4g8f6c2c4g7g6g2g3d7d5f1g2f8g7g1f3e8g8e1g1c7c6c4d5c6d5f3e5e7e6"},
    {"D79", 541, "d2d4g8f6c2c4g7g6g2g3d7d5f1g2f8g7g1f3e8g8e1g1c7c6c4d5c6d5f3e5f6g4"},
    {"E60", 297, "d2d4g8f6c2c4g7g6g2g3f8g7f1g2d7d5"},
    {"D71", 542, "d2d4g8f6c2c4g7g6g2g3f8g7f1g2d7d5c4d5f6d5"},
    {"E64", 932, "d2d4g8f6c2c4g7g6g2g3f8g7f1g2e8g8b1c3d7d6g1f3c7c5"},
    {"E60", 414, "d2d4g8f6c2c4g7g6h2h4"},
    {"A45", 409, "d2d4g8f6d4d5"},
    {"A45", 409, "d2d4g8f6e2e4"},
    {"A45", 409, "d2d4g8f6e2e4f6e4f1d3e4f6c1g5"},
    {"A45", 199, "d2d4g8f6f2f3d7d5b1c3"},
    {"A45", 409, "d2d4g8f6f2f3d7d5e2e4"},
    {"A45", 409, "d2d4g8f6f2f3d7d5g2g4"},
    {"A46", 409, "d2d4g8f6g1f3"},
    {"A46", 409, "d2d4g8f6g1f3a7a6"},
    {"A46", 409, "d2d4g8f6g1f3b7b5"},
    {"A47", 543, "d2d4g8f6g1f3b7b6"},
    {"A47", 409, "d2d4g8f6g1f3b7b6c2c3e7e5"},
    {"A47", 536, "d2d4g8f6g1f3b7b6g2g3c8b7f1g2c7c5"},
    {"A46", 409, "d2d4g8f6g1f3c7c5"},
    {"A43", 409, "d2d4g8f6g1f3c7c5d4d5b7b5"},
    {"A43", 264, "d2d4g8f6g1f3c7c5d4d5c5c4"},
    {"A46", 409, "d2d4g8f6g1f3c7c6"},
    {"D02", 535, "d2d4g8f6g1f3d7d5c1f4c7c5e2e3d8b6b1c3"},
    {"E14", 543, "d2d4g8f6g1f3d7d5c2c4e7e6e2e3b7b6b2b3c8b7f1d3b8d7e1g1f8d6c1b2e8g8b1d2"},
    {"A46", 409, "d2d4g8f6g1f3d7d6"},
    {"A46", 211, "d2d4g8f6g1f3e7e6b1c3d7d5c1g5"},
    {"A46", 413, "d2d4g8f6g1f3e7e6c1f4"},
    {"A46", 47, "d2d4g8f6g1f3e7e6c1g5"},
    {"A46", 47, "d2d4g8f6g1f3e7e6c1g5c7c5e2e4"},
    {"A46", 205, "d2d4g8f6g1f3e7e6c1g5d7d5e2e3c7c5c2c3d8b6"},
    {"A46", 48, "d2d4g8f6g1f3e7e6c1g5h7h6"},
    {"D30", 589, "d2d4g8f6g1f3e7e6c2c4d7d5c1g5c7c6b1d2b8d7e2e3"},
    {"A46", 763, "d2d4g8f6g1f3e7e6e2e3"},
    {"E14", 543, "d2d4g8f6g1f3e7e6e2e3b7b6f1d3c8b7b1d2c7c5b2b3f8e7c1b2d7d6e1g1e8g8c2c4"},
    {"D05", 214, "d2d4g8f6g1f3e7e6e2e3b7b6f1d3c8b7e1g1c7c5b2b3f8e7c1b2e8g8b1d2d7d5"},
    {"E14", 543, "d2d4g8f6g1f3e7e6e2e3b7b6f1d3c8b7e1g1c7c5c2c4"},
    {"E14", 543, "d2d4g8f6g1f3e7e6e2e3b7b6f1d3c8b7e1g1f8e7c2c4e8g8b1c3"},
    {"D05", 168, "d2d4g8f6g1f3e7e6e2e3c7c5f1d3d7d5b2b3"},
    {"D05", 169, "d2d4g8f6g1f3e7e6e2e3c7c5f1d3d7d5b2b3b8c6e1g1f8d6c1b2e8g8"},
    {"D05", 170, "d2d4g8f6g1f3e7e6e2e3c7c5f1d3d7d5b2b3b8c6e1g1f8e7c1b2e8g8"},
    {"D05", 214, "d2d4g8f6g1f3e7e6e2e3c7c5f1d3d7d5c2c3"},
    {"A46", 313, "d2d4g8f6g1f3f6e4"},
    {"A48", 409, "d2d4g8f6g1f3g7g6"},
    {"A48", 201, "d2d4g8f6g1f3g7g6b1c3d7d5c1f4"},
    {"A48", 201, "d2d4g8f6g1f3g7g6b1c3d7d5c1f4f8g7"},
    {"A48", 202, "d2d4g8f6g1f3g7g6b1c3d7d5c1f4f8g7e2e3e8g8f1e2"},
    {"A48", 534, "d2d4g8f6g1f3g7g6c1f4"},
    {"A48", 534, "d2d4g8f6g1f3g7g6c1f4f8g7e2e3"},
    {"A48", 534, "d2d4g8f6g1f3g7g6c1f4f8g7e2e3d7d6"},
    {"A48", 46, "d2d4g8f6g1f3g7g6c1g5"},
    {"A48", 46, "d2d4g8f6g1f3g7g6c1g5f8g7b1d2c7c5"},
    {"A48", 206, "d2d4g8f6g1f3g7g6c1g5f8g7b1d2d7d5e2e3e8g8"},
    {"E60", 938, "d2d4g8f6g1f3g7g6c2c4"},
    {"D85", 299, "d2d4g8f6g1f3g7g6c2c4f8g7b1c3d7d5c4d5f6d5e2e4d5c3b2c3c7c5a1b1"},
    {"D85", 299, "d2d4g8f6g1f3g7g6c2c4f8g7b1c3d7d5c4d5f6d5e2e4d5c3b2c3c7c5h2h3"},
    {"E60", 939, "d2d4g8f6g1f3g7g6c2c4f8g7b1c3e8g8e2e3d7d6f1e2b8c6"},
    {"D75", 541, "d2d4g8f6g1f3g7g6c2c4f8g7g2g3e8g8f1g2d7d5c4d5f6d5e1g1c7c5d4c5"},
    {"A48", 415, "d2d4g8f6g1f3g7g6e2e3f8g7f1d3d7d6"},
    {"A49", 409, "d2d4g8f6g1f3g7g6g2g3"},
    {"D77", 540, "d2d4g8f6g1f3g7g6g2g3f8g7f1g2e8g8e1g1d7d5c2c4"},
    {"A45", 410, "d2d4g8f6g2g3"},
    {"A45", 409, "d2d4g8f6g2g4"},
    {"A45", 409, "d2d4g8f6g2g4e7e5"},
    {"A45", 409, "d2d4g8f6g2g4f6g4"},
    {"A45", 409, "d2d4g8f6g2g4f6g4f2f3g4f6e2e4"},
    {"A00", 127, "e2e3"},
    {"A00", 127, "e2e3e7e5b1c3b8c6f2f4e5f4g1f3"},
    {"A00", 127, "e2e3e7e5b1c3d7d5f2f4e5f4g1f3"},
    {"A00", 127, "e2e3e7e5b1c3g8f6f2f4e5f4g1f3"},
    {"A00", 127, "e2e3e7e5f1c4b7b5c4b3"},
    {"B00", 182, "e2e4"},
    {"B00", 393, "e2e4a7a5"},
    {"B00", 393, "e2e4a7a5d2d4b8c6"},
    {"B00", 380, "e2e4a7a6"},
    {"B00", 380, "e2e4a7a6d2d4b7b5g1f3c8b7f1d3e7e6"},
    {"B00", 380, "e2e4a7a6d2d4e7e5"},
    {"B00", 372, "e2e4b7b6"},
    {"B00", 372, "e2e4b7b6d2d4c7c5d4c5b8c6"},
    {"B00", 372, "e2e4b7b6d2d4c8a6"},
    {"B00", 372, "e2e4b7b6d2d4c8b7c1g5"},
    {"B00", 372, "e2e4b7b6d2d4c8b7f2f3e7e5"},
    {"B00", 372, "e2e4b7b6d2d4c8b7g1f3"},
    {"B00", 141, "e2e4b8c6"},
    {"B00", 153, "e2e4b8c6b1c3e7e6"},
    {"B00", 141, "e2e4b8c6b1c3g7g6"},
    {"B00", 142, "e2e4b8c6b1c3g8f6d2d4e7e5"},
    {"B00", 141, "e2e4b8c6b2b4"},
    {"B00", 141, "e2e4b8c6d2d4"},
    {"B00", 141, "e2e4b8c6d2d4a7a6"},
    {"B00", 149, "e2e4b8c6d2d4d7d5"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3a7a6"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3d5e4"},
    {"B00", 125, "e2e4b8c6d2d4d7d5b1c3d5e4d4d5"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3d5e4d4d5c6b8f2f3"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3d5e4d4d5c6e5"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3e7e5"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3g7g6"},
    {"B00", 150, "e2e4b8c6d2d4d7d5b1c3g8f6"},
    {"B00", 149, "e2e4b8c6d2d4d7d5c1e3"},
    {"B00", 149, "e2e4b8c6d2d4d7d5e4d5c6b4"},
    {"B00", 152, "e2e4b8c6d2d4d7d5e4d5d8d5"},
    {"B00", 152, "e2e4b8c6d2d4d7d5e4d5d8d5b1c3"},
    {"B00", 151, "e2e4b8c6d2d4d7d5e4e5"},
    {"B00", 147, "e2e4b8c6d2d4d7d6"},
    {"B00", 143, "e2e4b8c6d2d4e7e5"},
    {"B00", 143, "e2e4b8c6d2d4e7e5d4d5"},
    {"B00", 144, "e2e4b8c6d2d4e7e5d4e5c6e5b1c3"},
    {"B00", 143, "e2e4b8c6d2d4e7e5d4e5c6e5f2f4e5c6"},
    {"B00", 146, "e2e4b8c6d2d4e7e5d4e5c6e5f2f4e5g6"},
    {"B00", 145, "e2e4b8c6d2d4e7e5d4e5c6e5g1f3"},
    {"B00", 143, "e2e4b8c6d2d4e7e5d4e5d7d6"},
    {"B00", 143, "e2e4b8c6d2d4e7e5d4e5d8h4"},
    {"B00", 143, "e2e4b8c6d2d4e7e5d4e5f7f6"},
    {"B00", 143, "e2e4b8c6d2d4e7e5d4e5f8c5"},
    {"B00", 141, "e2e4b8c6d2d4f7f6"},
    {"B00", 141, "e2e4b8c6f1b5"},
    {"B00", 141, "e2e4b8c6g1f3"},
    {"B00", 148, "e2e4b8c6g1f3d7d6"},
    {"B00", 141, "e2e4b8c6g1f3e7e6"},
    {"B00", 141, "e2e4b8c6g1f3f7f5"},
    {"B00", 141, "e2e4b8c6g1f3f7f5e4f5"},
    {"B00", 141, "e2e4b8c6g1f3g8f6e4e5f6g4"},
    {"B20", 764, "e2e4c7c5"},
    {"B20", 764, "e2e4c7c5a2a3"},
    {"B20", 764, "e2e4c7c5a2a4"},
    {"B20", 764, "e2e4c7c5b1a3"},
    {"B20", 764, "e2e4c7c5b1a3b8c6d2d4c5d4f1c4"},
    {"B23", 830, "e2e4c7c5b1c3"},
    {"B23", 830, "e2e4c7c5b1c3b8c6"},
    {"B23", 830, "e2e4c7c5b1c3b8c6d2d3g7g6g2g4"},
    {"B23", 766, "e2e4c7c5b1c3b8c6f2f4"},
    {"B23", 832, "e2e4c7c5b1c3b8c6g1e2"},
    {"B24", 833, "e2e4c7c5b1c3b8c6g2g3"},
    {"B24", 833, "e2e4c7c5b1c3b8c6g2g3g7g6"},
    {"B24", 833, "e2e4c7c5b1c3b8c6g2g3g7g6f1g2f8g7"},
    {"B24", 831, "e2e4c7c5b1c3b8c6g2g3g7g6f1g2f8g7d2d3e7e6c1e3c6d4c3e2"},
    {"B23", 830, "e2e4c7c5b1c3b8c6g2g4"},
    {"B74", 822, "e2e4c7c5b1c3d7d6f2f4b8c6g1f3g7g6d2d4c5d4f3d4f8g7c1e3g8f6f1e2e8g8d4b3c8e6e1g1c6a5f4f5e6c4b3a5c4e2d1e2d8a5g2g4"},
    {"B23", 830, "e2e4c7c5b1c3e7e6"},
    {"B23", 830, "e2e4c7c5b1c3e7e6f2f4b8c6g1f3d7d5"},
    {"B23", 830, "e2e4c7c5b1c3e7e6g1e2a7a6g2g3"},
    {"B23", 830, "e2e4c7c5b1c3e7e6g2g3"},
    {"B23", 830, "e2e4c7c5b1c3e7e6g2g3d7d5"},
    {"B20", 764, "e2e4c7c5b2b3"},
    {"B20", 764, "e2e4c7c5b2b3b7b6"},
    {"B20", 764, "e2e4c7c5b2b3d7d5c1b2"},
    {"B20", 861, "e2e4c7c5b2b4"},
    {"B20", 861, "e2e4c7c5b2b4c5b4a2a3"},
    {"B20", 861, "e2e4c7c5b2b4c5b4a2a3b4a3"},
    {"B20", 861, "e2e4c7c5b2b4c5b4c1b2"},
    {"B20", 861, "e2e4c7c5b2b4c5b4c2c4"},
    {"B22", 779, "e2e4c7c5c2c3"},
    {"B22", 779, "e2e4c7c5c2c3d7d5e4d5d8d5"},
    {"B22", 779, "e2e4c7c5c2c3d7d5e4d5g8f6"},
    {"B22", 779, "e2e4c7c5c2c3g8f6e4e5f6d5d2d4c5d4"},
    {"B20", 812, "e2e4c7c5c2c4"},
    {"B20", 812, "e2e4c7c5c2c4d7d6b1c3b8c6g2g3h7h5"},
    {"B20", 764, "e2e4c7c5d1g4"},
    {"B20", 764, "e2e4c7c5d2d3b8c6c2c3d7d6f2f4"},
    {"B21", 828, "e2e4c7c5d2d4"},
    {"B21", 828, "e2e4c7c5d2d4c5d4c2c3"},
    {"B21", 842, "e2e4c7c5d2d4c5d4c2c3d4c3"},
    {"B21", 843, "e2e4c7c5d2d4c5d4c2c3d4c3b1c3b8c6g1f3d7d6f1c4g7g6"},
    {"B21", 844, "e2e4c7c5d2d4c5d4c2c3d4c3b1c3b8c6g1f3e7e6f1c4f8c5"},
    {"B21", 843, "e2e4c7c5d2d4c5d4c2c3d4c3b1c3b8c6g1f3g7g6"},
    {"B21", 843, "e2e4c7c5d2d4c5d4c2c3d4c3b1c3d7d6g1f3g7g6"},
    {"B21", 843, "e2e4c7c5d2d4c5d4c2c3d4c3b1c3g7g6"},
    {"B21", 842, "e2e4c7c5d2d4c5d4c2c3d4c3g1f3"},
    {"B21", 839, "e2e4c7c5d2d4c5d4c2c3d4d3"},
    {"B21", 839, "e2e4c7c5d2d4c5d4c2c3d4d3c3c4"},
    {"B21", 839, "e2e4c7c5d2d4c5d4c2c3d7d5"},
    {"B21", 839, "e2e4c7c5d2d4c5d4c2c3d8a5"},
    {"B21", 839, "e2e4c7c5d2d4c5d4c2c3e7e5"},
    {"B21", 839, "e2e4c7c5d2d4c5d4c2c3g8f6"},
    {"B21", 828, "e2e4c7c5d2d4c5d4f2f4"},
    {"B21", 829, "e2e4c7c5d2d4c5d4g1f3"},
    {"B21", 829, "e2e4c7c5d2d4c5d4g1f3e7e5c2c3"},
    {"B20", 764, "e2e4c7c5e1e2"},
    {"B20", 765, "e2e4c7c5f1c4"},
    {"B21", 767, "e2e4c7c5f2f4"},
    {"B21", 767, "e2e4c7c5f2f4b8c6g1f3e7e6"},
    {"B21", 767, "e2e4c7c5f2f4b8c6g1f3e7e6d2d3"},
    {"B21", 767, "e2e4c7c5f2f4b8c6g1f3g7g6f1b5f8g7"},
    {"B21", 767, "e2e4c7c5f2f4d7d5b1c3"},
    {"B21", 767, "e2e4c7c5f2f4d7d5e4d5g8f6"},
    {"B21", 124, "e2e4c7c5f2f4d7d5g1f3d5e4"},
    {"C30", 564, "e2e4c7c5f2f4e7e5"},
    {"B20", 786, "e2e4c7c5g1e2"},
    {"B27", 764, "e2e4c7c5g1f3"},
    {"B28", 802, "e2e4c7c5g1f3a7a6"},
    {"B28", 802, "e2e4c7c5g1f3a7a6b1c3"},
    {"B28", 802, "e2e4c7c5g1f3a7a6b2b3"},
    {"B28", 804, "e2e4c7c5g1f3a7a6b2b4"},
    {"B28", 802, "e2e4c7c5g1f3a7a6c2c3"},
    {"B28", 802, "e2e4c7c5g1f3a7a6c2c3b7b5"},
    {"B28", 802, "e2e4c7c5g1f3a7a6c2c3d7d5e4d5g8f6"},
    {"B28", 802, "e2e4c7c5g1f3a7a6c2c3d7d6"},
    {"B28", 802, "e2e4c7c5g1f3a7a6c2c3g8f6"},
    {"B28", 803, "e2e4c7c5g1f3a7a6c2c4"},
    {"B28", 803, "e2e4c7c5g1f3a7a6c2c4d7d6"},
    {"B28", 803, "e2e4c7c5g1f3a7a6c2c4e7e6"},
    {"B28", 802, "e2e4c7c5g1f3a7a6d2d3"},
    {"B28", 802, "e2e4c7c5g1f3a7a6d2d4"},
    {"B28", 802, "e2e4c7c5g1f3a7a6d2d4c5d4c2c3"},
    {"B28", 802, "e2e4c7c5g1f3a7a6d2d4c5d4d1d4"},
    {"B28", 802, "e2e4c7c5g1f3a7a6d2d4c5d4f1c4"},
    {"B28", 802, "e2e4c7c5g1f3a7a6d2d4c5d4f3d4e7e5"},
    {"B28", 802, "e2e4c7c5g1f3a7a6f1e2"},
    {"B28", 802, "e2e4c7c5g1f3a7a6g2g3"},
    {"B27", 764, "e2e4c7c5g1f3b7b5"},
    {"B27", 764, "e2e4c7c5g1f3b7b6"},
    {"B30", 764, "e2e4c7c5g1f3b8c6"},
    {"B30", 830, "e2e4c7c5g1f3b8c6b1c3e7e5"},
    {"B30", 764, "e2e4c7c5g1f3b8c6b2b4"},
    {"B32", 840, "e2e4c7c5g1f3b8c6d2d4"},
    {"B32", 840, "e2e4c7c5g1f3b8c6d2d4c5d4"},
    {"B32", 840, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4"},
    {"B32", 803, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4a7a6c2c4e7e5"},
    {"B32", 840, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4d7d5"},
    {"B32", 840, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4d8b6"},
    {"B32", 840, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4d8c7"},
    {"B32", 787, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4e7e5"},
    {"B32", 781, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4e7e5d4b5d7d6"},
    {"B32", 856, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6"},
    {"B34", 860, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6b1c3"},
    {"B35", 819, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6b1c3f8g7c1e3g8f6f1c4d7d6"},
    {"B74", 822, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6b1c3f8g7c1e3g8f6f1e2e8g8d4b3d7d6e1g1c8e6f2f4c6a5f4f5e6c4e2d3"},
    {"B74", 822, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6b1c3f8g7c1e3g8f6f1e2e8g8e1g1d7d6d4b3a7a5"},
    {"B73", 822, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6c1e3f8g7f1e2g8f6b1c3e8g8e1g1d7d6f2f4d8b6e4e5"},
    {"B36", 859, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6c2c4"},
    {"B37", 857, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6c2c4f8g7d4c2d7d6f1e2g8h6"},
    {"B34", 858, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g7g6d4c6"},
    {"B33", 840, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6"},
    {"B61", 773, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6c1g5c8d7d1d2"},
    {"B67", 768, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6c1g5e7e6d1d2a7a6e1c1c8d7"},
    {"B64", 771, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6c1g5e7e6d1d2f8e7e1c1e8g8f2f4e6e5"},
    {"B62", 768, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6c1g5e7e6d4b3"},
    {"B60", 770, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6c1g5g7g6"},
    {"B56", 818, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6d4e2"},
    {"B57", 834, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6f1c4d8b6"},
    {"B88", 776, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6f1c4e7e6"},
    {"B89", 778, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6f1c4e7e6c1e3"},
    {"B88", 777, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6f1c4e7e6c4b3f8e7c1e3e8g8f2f4"},
    {"B59", 780, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6f1e2e7e5d4b3"},
    {"B58", 780, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6f1e2e7e5d4c6"},
    {"B72", 822, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3d7d6f1e2g7g6c1e3f8g7d1d2"},
    {"B33", 806, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3e7e5"},
    {"B33", 807, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3e7e5d4b3"},
    {"B33", 811, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3e7e5d4b5d7d6c1g5a7a6b5a3b7b5c3d5"},
    {"B33", 809, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3e7e5d4b5d7d6c1g5a7a6b5a3c8e6"},
    {"B33", 810, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3e7e5d4c6"},
    {"B33", 808, "e2e4c7c5g1f3b8c6d2d4c5d4f3d4g8f6b1c3e7e5d4f3"},
    {"B32", 840, "e2e4c7c5g1f3b8c6d2d4e7e6"},
    {"B30", 774, "e2e4c7c5g1f3b8c6f1b5"},
    {"B30", 774, "e2e4c7c5g1f3b8c6f1b5c6a5b2b4"},
    {"B30", 774, "e2e4c7c5g1f3b8c6f1b5c6b8"},
    {"B31", 775, "e2e4c7c5g1f3b8c6f1b5g7g6"},
    {"B50", 846, "e2e4c7c5g1f3d7d6"},
    {"B50", 861, "e2e4c7c5g1f3d7d6b2b4"},
    {"B50", 841, "e2e4c7c5g1f3d7d6c2c3"},
    {"B50", 846, "e2e4c7c5g1f3d7d6d2d4"},
    {"B50", 846, "e2e4c7c5g1f3d7d6d2d4c5d4"},
    {"B50", 846, "e2e4c7c5g1f3d7d6d2d4c5d4c2c3"},
    {"B53", 816, "e2e4c7c5g1f3d7d6d2d4c5d4d1d4"},
    {"B53", 817, "e2e4c7c5g1f3d7d6d2d4c5d4d1d4b8c6f1b5d8d7"},
    {"B54", 823, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g7g6"},
    {"B54", 847, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6"},
    {"B90", 788, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6"},
    {"B90", 790, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6c1e3"},
    {"B80", 849, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6c1e3e7e6d1d2"},
    {"B90", 849, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6c1e3e7e6f2f3"},
    {"B90", 848, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6c1e3e7e6g2g4"},
    {"B96", 793, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6c1g5e7e6f2f4b7b5"},
    {"B97", 794, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6c1g5e7e6f2f4d8b6"},
    {"B99", 795, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6c1g5e7e6f2f4f8e7d1f3d8c7e1c1b8d7"},
    {"B90", 791, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6f1c4"},
    {"B87", 776, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6f1c4e7e6c4b3b7b5"},
    {"B92", 792, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6f1e2"},
    {"B84", 854, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6f1e2e7e6"},
    {"B84", 796, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6f1e2e7e6e1g1b8d7"},
    {"B93", 789, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6f2f4"},
    {"B85", 854, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3a7a6f2f4e7e6f1e2d8c7e1g1b8c6"},
    {"B56", 834, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6"},
    {"B60", 768, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6c1g5"},
    {"B60", 773, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6c1g5c8d7"},
    {"B63", 771, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6c1g5e7e6d1d2f8e7"},
    {"B62", 772, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6c1g5e7e6d4c6"},
    {"B62", 769, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6c1g5e7e6f1b5"},
    {"B57", 835, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6f1c4"},
    {"B89", 778, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6f1c4e7e6c1e3f8e7c4b3e8g8e1g1c6a5f2f4b7b6"},
    {"B58", 780, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6f1e2e7e5"},
    {"B56", 836, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3b8c6g2g3"},
    {"B70", 819, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3g7g6"},
    {"B75", 824, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3g7g6c1e3b8c6f2f3h7h5"},
    {"B72", 822, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3g7g6c1e3f8g7f1e2"},
    {"B75", 824, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3g7g6c1e3f8g7f2f3"},
    {"B70", 822, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3g7g6f1e2"},
    {"B71", 820, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3g7g6f2f4"},
    {"B70", 821, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6b1c3g7g6g2g3"},
    {"B54", 805, "e2e4c7c5g1f3d7d6d2d4c5d4f3d4g8f6f2f3"},
    {"B50", 846, "e2e4c7c5g1f3d7d6d2d4g8f6"},
    {"B50", 846, "e2e4c7c5g1f3d7d6d2d4g8f6d4c5f6e4"},
    {"B51", 837, "e2e4c7c5g1f3d7d6f1b5"},
    {"B52", 838, "e2e4c7c5g1f3d7d6f1b5c8d7"},
    {"B50", 846, "e2e4c7c5g1f3d7d6f1d3"},
    {"B50", 846, "e2e4c7c5g1f3d7d6g2g3b7b5"},
    {"B27", 764, "e2e4c7c5g1f3d8a5"},
    {"B27", 764, "e2e4c7c5g1f3d8c7"},
    {"B27", 764, "e2e4c7c5g1f3e7e5"},
    {"B40", 862, "e2e4c7c5g1f3e7e6"},
    {"B40", 782, "e2e4c7c5g1f3e7e6b1c3a7a6g2g3b7b5d2d4c5d4f3d4"},
    {"B40", 862, "e2e4c7c5g1f3e7e6b2b3"},
    {"B40", 862, "e2e4c7c5g1f3e7e6b2b4"},
    {"B40", 841, "e2e4c7c5g1f3e7e6c2c3"},
    {"B40", 779, "e2e4c7c5g1f3e7e6c2c3g8f6e4e5f6d5d2d4b8c6"},
    {"B40", 862, "e2e4c7c5g1f3e7e6c2c4"},
    {"B40", 862, "e2e4c7c5g1f3e7e6d2d4a7a6"},
    {"B40", 863, "e2e4c7c5g1f3e7e6d2d4c5d4"},
    {"B40", 863, "e2e4c7c5g1f3e7e6d2d4c5d4c2c3"},
    {"B41", 782, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4a7a6"},
    {"B41", 784, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4a7a6c2c4"},
    {"B42", 785, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4a7a6f1d3"},
    {"B42", 783, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4a7a6f1d3f8c5"},
    {"B44", 813, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6"},
    {"B83", 855, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6b1c3d7d6f1e2g8f6"},
    {"B47", 814, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6b1c3d8c7"},
    {"B85", 854, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6b1c3d8c7f1e2a7a6e1g1g8f6c1e3d7d6f2f4"},
    {"B85", 848, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6b1c3d8c7f1e2a7a6e1g1g8f6c1e3f8e7f2f4d7d6d1e1e8g8"},
    {"B85", 854, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6b1c3d8c7f1e2a7a6e1g1g8f6g1h1f8e7f2f4d7d6a2a4"},
    {"B45", 826, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6b1c3g8f6"},
    {"B45", 827, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6b1c3g8f6d4c6"},
    {"B44", 815, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4b8c6d4b5d7d6c2c4g8f6b1c3a7a6b5a3f8e7f1e2e8g8e1g1b7b6"},
    {"B40", 863, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4d8b6"},
    {"B40", 863, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4f8c5"},
    {"B40", 863, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6"},
    {"B80", 848, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6"},
    {"B80", 851, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6f1b5"},
    {"B86", 776, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6f1c4"},
    {"B83", 854, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6f1e2"},
    {"B83", 855, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6f1e2f8e7e1g1e8g8f2f4b8c6c1e3"},
    {"B82", 852, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6f2f4b8c6c1e3f8e7d1f3"},
    {"B80", 853, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6g2g3"},
    {"B81", 850, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3d7d6g2g4"},
    {"B40", 825, "e2e4c7c5g1f3e7e6d2d4c5d4f3d4g8f6b1c3f8b4"},
    {"B40", 862, "e2e4c7c5g1f3e7e6d2d4d7d5"},
    {"B27", 764, "e2e4c7c5g1f3f7f5"},
    {"B27", 764, "e2e4c7c5g1f3f7f5e4f5g8h6"},
    {"B27", 845, "e2e4c7c5g1f3g7g6"},
    {"B27", 238, "e2e4c7c5g1f3g7g6c2c3f8g7d2d4d8a5"},
    {"B27", 845, "e2e4c7c5g1f3g7g6c2c4f8h6"},
    {"B27", 845, "e2e4c7c5g1f3g7g6d2d4"},
    {"B74", 822, "e2e4c7c5g1f3g7g6d2d4c5d4f3d4g8f6b1c3d7d6f1e2f8g7e1g1e8g8c1e3b8c6d4b3c8e6f2f4c6a5f4f5e6c4e2d3c4d3c2d3d6d5"},
    {"B27", 845, "e2e4c7c5g1f3g7g6d2d4f7f5"},
    {"B27", 845, "e2e4c7c5g1f3g7g6d2d4f8g7"},
    {"B27", 903, "e2e4c7c5g1f3g7g6d2d4f8g7b1c3d8a5"},
    {"B27", 238, "e2e4c7c5g1f3g7g6d2d4f8g7b1c3d8a5c1d2"},
    {"B27", 238, "e2e4c7c5g1f3g7g6d2d4f8g7b1c3d8a5c1e3"},
    {"B27", 238, "e2e4c7c5g1f3g7g6d2d4f8g7b1c3d8a5d4d5"},
    {"B27", 238, "e2e4c7c5g1f3g7g6d2d4f8g7d4c5d8a5"},
    {"B27", 764, "e2e4c7c5g1f3g7g6d2d4f8g7d4c5d8a5b1c3g7c3b2c3a5c3"},
    {"B29", 797, "e2e4c7c5g1f3g8f6"},
    {"B29", 800, "e2e4c7c5g1f3g8f6b1c3"},
    {"B92", 792, "e2e4c7c5g1f3g8f6b1c3d7d6d2d4c5d4f3d4a7a6f1e2e7e5d4b3c8e6c1e3"},
    {"B29", 798, "e2e4c7c5g1f3g8f6e4e5"},
    {"B29", 801, "e2e4c7c5g1f3g8f6e4e5f6d5b1c3d5c3"},
    {"B29", 799, "e2e4c7c5g1f3g8f6e4e5f6d5b1c3e7e6c3d5e6d5d2d4b8c6"},
    {"B27", 764, "e2e4c7c5g1f3h7h6"},
    {"B20", 764, "e2e4c7c5g1h3"},
    {"B20", 764, "e2e4c7c5g2g3"},
    {"B20", 764, "e2e4c7c5g2g4"},
    {"B20", 764, "e2e4c7c5h2h4"},
    {"B10", 314, "e2e4c7c6"},
    {"B10", 314, "e2e4c7c6b1c3"},
    {"B10", 314, "e2e4c7c6b1c3d7d5"},
    {"B10", 314, "e2e4c7c6b1c3d7d5d1f3"},
    {"B10", 314, "e2e4c7c6b1c3d7d5d2d3d5e4c1g5"},
    {"B10", 325, "e2e4c7c6b1c3d7d5g1f3"},
    {"B11", 325, "e2e4c7c6b1c3d7d5g1f3c8g4"},
    {"B11", 325, "e2e4c7c6b1c3d7d5g1f3c8g4h2h3g4f3"},
    {"B11", 325, "e2e4c7c6b1c3d7d5g1f3c8g4h2h3g4h5"},
    {"B10", 325, "e2e4c7c6b1c3d7d5g1f3d5e4f3g5"},
    {"B10", 314, "e2e4c7c6b1c3d7d5h2h3"},
    {"B10", 314, "e2e4c7c6b2b3"},
    {"B10", 314, "e2e4c7c6b2b4"},
    {"B10", 314, "e2e4c7c6b2b4d7d5b4b5"},
    {"B10", 314, "e2e4c7c6b2b4e7e5c1b2"},
    {"B10", 339, "e2e4c7c6c2c4"},
    {"B10", 339, "e2e4c7c6c2c4d7d5"},
    {"B10", 339, "e2e4c7c6c2c4d7d5c4d5c6d5d1b3"},
    {"B10", 339, "e2e4c7c6c2c4d7d5e4d5c6d5c4d5d8d5"},
    {"B10", 340, "e2e4c7c6c2c4d7d5e4d5c6d5c4d5g8f6"},
    {"B10", 339, "e2e4c7c6c2c4d7d5e4e5"},
    {"B10", 339, "e2e4c7c6c2c4e7e5"},
    {"B10", 318, "e2e4c7c6d2d3"},
    {"B12", 314, "e2e4c7c6d2d4"},
    {"B12", 314, "e2e4c7c6d2d4b8a6"},
    {"B12", 314, "e2e4c7c6d2d4b8a6b1c3a6c7"},
    {"B12", 314, "e2e4c7c6d2d4d7d5"},
    {"B15", 314, "e2e4c7c6d2d4d7d5b1c3"},
    {"B15", 314, "e2e4c7c6d2d4d7d5b1c3b7b5"},
    {"B15", 314, "e2e4c7c6d2d4d7d5b1c3d5e4"},
    {"B17", 322, "e2e4c7c6d2d4d7d5b1c3d5e4c3e4b8d7g1f3g8f6e4g3"},
    {"B15", 324, "e2e4c7c6d2d4d7d5b1c3d5e4c3e4g8f6e4f6e7f6"},
    {"B16", 319, "e2e4c7c6d2d4d7d5b1c3d5e4c3e4g8f6e4f6g7f6"},
    {"B15", 314, "e2e4c7c6d2d4d7d5b1c3d5e4f1c4"},
    {"B15", 314, "e2e4c7c6d2d4d7d5b1c3d5e4f2f3"},
    {"B15", 314, "e2e4c7c6d2d4d7d5b1c3g7g6"},
    {"B15", 314, "e2e4c7c6d2d4d7d5b1c3g8f6"},
    {"B12", 338, "e2e4c7c6d2d4d7d5b1d2"},
    {"B15", 331, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4"},
    {"B17", 320, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4b8d7"},
    {"B17", 322, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4b8d7e4g5"},
    {"B17", 321, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4b8d7f1c4g8f6e4g5e7e6d1e2d7b6"},
    {"B18", 332, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4c8f5"},
    {"B18", 335, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4c8f5e4g3f5g6h2h4"},
    {"B19", 334, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4c8f5e4g3f5g6h2h4h7h6g1f3b8d7h4h5"},
    {"B19", 333, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4c8f5e4g3f5g6h2h4h7h6g1f3b8d7h4h5g6h7f1d3h7d3d1d3g8f6c1d2e7e6e1c1f8d6"},
    {"B16", 331, "e2e4c7c6d2d4d7d5b1d2d5e4d2e4h7h6"},
    {"B12", 338, "e2e4c7c6d2d4d7d5b1d2d8b6"},
    {"B12", 314, "e2e4c7c6d2d4d7d5c1e3"},
    {"B13", 336, "e2e4c7c6d2d4d7d5e4d5"},
    {"B13", 336, "e2e4c7c6d2d4d7d5e4d5c6d5"},
    {"B13", 336, "e2e4c7c6d2d4d7d5e4d5c6d5c1f4"},
    {"B13", 315, "e2e4c7c6d2d4d7d5e4d5c6d5c2c4"},
    {"B14", 317, "e2e4c7c6d2d4d7d5e4d5c6d5c2c4g8f6b1c3e7e6g1f3f8b4"},
    {"B14", 316, "e2e4c7c6d2d4d7d5e4d5c6d5c2c4g8f6b1c3g7g6"},
    {"B13", 337, "e2e4c7c6d2d4d7d5e4d5c6d5f1d3b8c6c2c3g8f6c1f4"},
    {"B13", 336, "e2e4c7c6d2d4d7d5e4d5c6d5g1f3b8c6"},
    {"B13", 336, "e2e4c7c6d2d4d7d5e4d5c6d5g2g4"},
    {"B12", 326, "e2e4c7c6d2d4d7d5e4e5"},
    {"B12", 327, "e2e4c7c6d2d4d7d5e4e5c6c5"},
    {"B12", 326, "e2e4c7c6d2d4d7d5e4e5c8f5b1c3"},
    {"B12", 326, "e2e4c7c6d2d4d7d5e4e5c8f5b1c3d8b6"},
    {"B12", 326, "e2e4c7c6d2d4d7d5e4e5c8f5b2b4"},
    {"B12", 326, "e2e4c7c6d2d4d7d5e4e5c8f5g1e2"},
    {"B12", 329, "e2e4c7c6d2d4d7d5e4e5c8f5g1f3"},
    {"B12", 330, "e2e4c7c6d2d4d7d5e4e5c8f5g2g4"},
    {"B12", 328, "e2e4c7c6d2d4d7d5e4e5c8f5h2h4"},
    {"B12", 323, "e2e4c7c6d2d4d7d5f2f3"},
    {"B12", 314, "e2e4c7c6d2d4d7d5g1f3d5e4f3g5"},
    {"B12", 314, "e2e4c7c6d2d4f7f5"},
    {"B12", 314, "e2e4c7c6d2d4g8f6"},
    {"B10", 314, "e2e4c7c6f1c4"},
    {"B10", 314, "e2e4c7c6f1c4d7d5c4b3d5e4d1h5"},
    {"B10", 314, "e2e4c7c6g1f3d7d5d2d3"},
    {"B10", 314, "e2e4c7c6g1f3d7d5d2d3d5e4f3g5"},
    {"B10", 314, "e2e4c7c6g1f3d7d5e4d5c6d5f3e5"},
    {"B10", 314, "e2e4c7c6g2g4"},
    {"B10", 314, "e2e4c7c6g2g4d7d5b1c3d5e4d2d3"},
    {"B01", 864, "e2e4d7d5"},
    {"B01", 125, "e2e4d7d5b1c3d5e4c3e4e7e5"},
    {"B01", 864, "e2e4d7d5b2b3"},
    {"B01", 864, "e2e4d7d5b2b4"},
    {"B01", 864, "e2e4d7d5e4d5c7c6"},
    {"B01", 864, "e2e4d7d5e4d5c7c6d5c6b8c6"},
    {"B01", 864, "e2e4d7d5e4d5c7c6d5c6e7e5"},
    {"B01", 864, "e2e4d7d5e4d5d8d5"},
    {"B01", 870, "e2e4d7d5e4d5d8d5b1c3d5a5"},
    {"B01", 870, "e2e4d7d5e4d5d8d5b1c3d5a5b2b4"},
    {"B01", 874, "e2e4d7d5e4d5d8d5b1c3d5a5d2d4e7e5"},
    {"B01", 871, "e2e4d7d5e4d5d8d5b1c3d5a5d2d4g8f6"},
    {"B01", 873, "e2e4d7d5e4d5d8d5b1c3d5a5d2d4g8f6g1f3c8f5"},
    {"B01", 867, "e2e4d7d5e4d5d8d5b1c3d5a5d2d4g8f6g1f3c8f5f3e5c7c6g2g4"},
    {"B01", 869, "e2e4d7d5e4d5d8d5b1c3d5a5d2d4g8f6g1f3c8g4h2h3"},
    {"B01", 868, "e2e4d7d5e4d5d8d5b1c3d5d6"},
    {"B01", 868, "e2e4d7d5e4d5d8d5b1c3d5d6d2d4c7c6"},
    {"B01", 865, "e2e4d7d5e4d5d8d5b1c3d5d8"},
    {"B01", 866, "e2e4d7d5e4d5d8d5b1c3d5d8d2d4g8f6g1f3c8g4"},
    {"B01", 864, "e2e4d7d5e4d5e7e5d5e6c8e6"},
    {"B01", 878, "e2e4d7d5e4d5g8f6"},
    {"B01", 875, "e2e4d7d5e4d5g8f6c2c4c7c6"},
    {"B01", 872, "e2e4d7d5e4d5g8f6c2c4e7e6"},
    {"B01", 878, "e2e4d7d5e4d5g8f6d2d4"},
    {"B01", 878, "e2e4d7d5e4d5g8f6d2d4c7c6d5c6e7e5"},
    {"B01", 876, "e2e4d7d5e4d5g8f6d2d4c8g4"},
    {"B01", 876, "e2e4d7d5e4d5g8f6d2d4c8g4f1b5c7c6"},
    {"B01", 876, "e2e4d7d5e4d5g8f6d2d4c8g4f1e2"},
    {"B01", 877, "e2e4d7d5e4d5g8f6d2d4c8g4g1f3"},
    {"B01", 878, "e2e4d7d5e4d5g8f6d2d4f6d5"},
    {"B01", 878, "e2e4d7d5e4d5g8f6d2d4f6d5c2c4d5b4"},
    {"B01", 878, "e2e4d7d5e4d5g8f6d2d4f6d5g1f3c8g4"},
    {"B01", 878, "e2e4d7d5e4d5g8f6d2d4f6d5g1f3g7g6"},
    {"B01", 878, "e2e4d7d5e4d5g8f6d2d4g7g6"},
    {"B01", 879, "e2e4d7d5e4d5g8f6d2d4g7g6c2c4b7b5"},
    {"A06", 180, "e2e4d7d5g1f3"},
    {"B00", 373, "e2e4d7d6"},
    {"B00", 373, "e2e4d7d6d2d4"},
    {"B00", 235, "e2e4d7d6d2d4b8d7"},
    {"B07", 182, "e2e4d7d6d2d4e7e5"},
    {"A82", 235, "e2e4d7d6d2d4f7f5"},
    {"B00", 373, "e2e4d7d6d2d4g8f6"},
    {"B07", 236, "e2e4d7d6d2d4g8f6b1c3b8d7"},
    {"B07", 236, "e2e4d7d6d2d4g8f6b1c3b8d7f2f4"},
    {"B07", 236, "e2e4d7d6d2d4g8f6b1c3b8d7f2f4e7e5"},
    {"C41", 396, "e2e4d7d6d2d4g8f6b1c3b8d7g1f3e7e5f1c4f8e7d4e5d6e5c4f7"},
    {"B07", 237, "e2e4d7d6d2d4g8f6b1c3b8d7g2g4"},
    {"B07", 1019, "e2e4d7d6d2d4g8f6b1c3c7c6"},
    {"C41", 396, "e2e4d7d6d2d4g8f6b1c3e7e5g1f3b8d7f1c4f8e7e1g1e8g8d1e2c7c6a2a4e5d4"},
    {"B07", 373, "e2e4d7d6d2d4g8f6b1c3g7g6"},
    {"B07", 375, "e2e4d7d6d2d4g8f6b1c3g7g6c1e3c7c6d1d2"},
    {"B07", 375, "e2e4d7d6d2d4g8f6b1c3g7g6c1e3c7c6h2h3"},
    {"B07", 376, "e2e4d7d6d2d4g8f6b1c3g7g6c1g5"},
    {"B07", 373, "e2e4d7d6d2d4g8f6b1c3g7g6f1c4"},
    {"B07", 379, "e2e4d7d6d2d4g8f6b1c3g7g6f1e2f8g7h2h4"},
    {"B09", 374, "e2e4d7d6d2d4g8f6b1c3g7g6f2f4"},
    {"B08", 377, "e2e4d7d6d2d4g8f6b1c3g7g6g1f3"},
    {"B08", 377, "e2e4d7d6d2d4g8f6b1c3g7g6g1f3f8g7"},
    {"B08", 378, "e2e4d7d6d2d4g8f6b1c3g7g6g1f3f8g7h2h3"},
    {"B07", 373, "e2e4d7d6d2d4g8f6b1c3g7g6g2g3"},
    {"B00", 236, "e2e4d7d6d2d4g8f6f2f3"},
    {"B00", 373, "e2e4d7d6d2d4g8f6g1f3"},
    {"B00", 235, "e2e4d7d6f2f4"},
    {"B00", 235, "e2e4d7d6f2f4d6d5e4d5g8f6"},
    {"B00", 235, "e2e4d7d6g2g4"},
    {"B00", 235, "e2e4d7d6h2h4"},
    {"C20", 182, "e2e4e7e5"},
    {"C20", 182, "e2e4e7e5a2a3"},
    {"C25", 55, "e2e4e7e5b1c3"},
    {"C25", 71, "e2e4e7e5b1c3b8c6"},
    {"C25", 71, "e2e4e7e5b1c3b8c6d2d4"},
    {"C25", 72, "e2e4e7e5b1c3b8c6d2d4f7f5"},
    {"C25", 58, "e2e4e7e5b1c3b8c6f1c4f8c5d1g4d8f6c3d5"},
    {"C28", 61, "e2e4e7e5b1c3b8c6f1c4g8f6"},
    {"C28", 194, "e2e4e7e5b1c3b8c6f1c4g8f6d2d3f8b4g1e2"},
    {"C25", 73, "e2e4e7e5b1c3b8c6f2f4"},
    {"C25", 77, "e2e4e7e5b1c3b8c6f2f4e5f4d2d4"},
    {"C25", 78, "e2e4e7e5b1c3b8c6f2f4e5f4d2d4d8h4e1e2"},
    {"C25", 73, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3"},
    {"C25", 79, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3f8e7"},
    {"C25", 55, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3g7g5d2d4g5g4f1c4g4f3e1g1d7d5e4d5c8g4d5c6"},
    {"C25", 70, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3g7g5f1c4g5g4e1g1"},
    {"C25", 76, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3g7g5f1c4g5g4e1g1g4f3"},
    {"C25", 55, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3g7g5f1c4g5g4e1g1g4f3d1f3c6e5f3f4d8f6"},
    {"C25", 74, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3g7g5h2h4g5g4f3g5"},
    {"C25", 75, "e2e4e7e5b1c3b8c6f2f4e5f4g1f3g7g5h2h4g5g4f3g5d7d6"},
    {"C25", 73, "e2e4e7e5b1c3b8c6f2f4f8c5f4e5d7d6"},
    {"C25", 57, "e2e4e7e5b1c3b8c6g2g3"},
    {"C25", 55, "e2e4e7e5b1c3d7d6f2f4"},
    {"C25", 55, "e2e4e7e5b1c3f8b4d1g4g8f6"},
    {"C25", 55, "e2e4e7e5b1c3f8c5"},
    {"C25", 55, "e2e4e7e5b1c3f8c5c3a4"},
    {"C25", 55, "e2e4e7e5b1c3f8c5d1g4"},
    {"C26", 62, "e2e4e7e5b1c3g8f6"},
    {"C26", 62, "e2e4e7e5b1c3g8f6a2a3"},
    {"C26", 58, "e2e4e7e5b1c3g8f6f1c4"},
    {"C27", 63, "e2e4e7e5b1c3g8f6f1c4f6e4"},
    {"C27", 60, "e2e4e7e5b1c3g8f6f1c4f6e4d1h5e4d6c4b3b8c6c3b5g7g6h5f3f7f5f3d5d8e7b5c7e8d8c7a8b7b6"},
    {"C27", 58, "e2e4e7e5b1c3g8f6f1c4f6e4d1h5e4d6c4b3f8e7"},
    {"C27", 59, "e2e4e7e5b1c3g8f6f1c4f6e4d1h5e4d6c4b3f8e7g1f3b8c6f3e5"},
    {"C26", 58, "e2e4e7e5b1c3g8f6f1c4f8b4"},
    {"C26", 194, "e2e4e7e5b1c3g8f6f1c4f8c5d2d3"},
    {"C26", 58, "e2e4e7e5b1c3g8f6f1c4f8c5g1e2b7b5"},
    {"C29", 64, "e2e4e7e5b1c3g8f6f2f4"},
    {"C29", 68, "e2e4e7e5b1c3g8f6f2f4d7d5"},
    {"C29", 67, "e2e4e7e5b1c3g8f6f2f4d7d5d2d3"},
    {"C31", 568, "e2e4e7e5b1c3g8f6f2f4d7d5e4d5e5e4d2d3f8b4c1d2e4e3"},
    {"C29", 65, "e2e4e7e5b1c3g8f6f2f4d7d5f4e5f6e4d1f3"},
    {"C29", 69, "e2e4e7e5b1c3g8f6f2f4d7d5f4e5f6e4d2d3"},
    {"C29", 66, "e2e4e7e5b1c3g8f6f2f4d7d5f4e5f6e4g1f3f8e7"},
    {"C26", 56, "e2e4e7e5b1c3g8f6g2g3"},
    {"C26", 56, "e2e4e7e5b1c3g8f6g2g3d7d5e4d5c7c6"},
    {"C26", 57, "e2e4e7e5b1c3g8f6g2g3f8c5f1g2b8c6g1e2d7d5e4d5"},
    {"C20", 190, "e2e4e7e5b2b3"},
    {"C20", 182, "e2e4e7e5c2c3"},
    {"C20", 182, "e2e4e7e5c2c3d7d5d1h5f8d6"},
    {"C20", 182, "e2e4e7e5c2c3f7f5"},
    {"C20", 1, "e2e4e7e5c2c4"},
    {"C20", 182, "e2e4e7e5c2c4d7d5"},
    {"C20", 190, "e2e4e7e5d1e2b8c6c2c3g8f6g1f3f8c5d2d4e5d4c3d4c6d4"},
    {"C20", 183, "e2e4e7e5d1f3"},
    {"C20", 190, "e2e4e7e5d1g4g8f6g4f5"},
    {"C20", 187, "e2e4e7e5d1h5"},
    {"C20", 187, "e2e4e7e5d1h5g8f6"},
    {"C20", 182, "e2e4e7e5d2d3"},
    {"C20", 182, "e2e4e7e5d2d3d7d5e4d5c7c6d5c6b8c6"},
    {"C20", 182, "e2e4e7e5d2d3f7f5"},
    {"C20", 182, "e2e4e7e5d2d3g8f6f2f4f8c5"},
    {"C20", 1015, "e2e4e7e5d2d4"},
    {"C20", 182, "e2e4e7e5d2d4d7d5"},
    {"C20", 184, "e2e4e7e5d2d4d7d6d4e5c8d7"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4"},
    {"C21", 760, "e2e4e7e5d2d4e5d4c2c3"},
    {"C21", 720, "e2e4e7e5d2d4e5d4c2c3d4c3"},
    {"C21", 721, "e2e4e7e5d2d4e5d4c2c3d4c3f1c4c3b2c1b2d8e7"},
    {"C21", 722, "e2e4e7e5d2d4e5d4c2c3d4c3f1c4c3b2c1b2g8f6"},
    {"C21", 575, "e2e4e7e5d2d4e5d4c2c3d7d5"},
    {"C21", 720, "e2e4e7e5d2d4e5d4c2c3g8e7"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4d1d4"},
    {"C22", 1018, "e2e4e7e5d2d4e5d4d1d4b8c6"},
    {"C22", 1018, "e2e4e7e5d2d4e5d4d1d4b8c6d4c4"},
    {"C22", 1018, "e2e4e7e5d2d4e5d4d1d4b8c6d4e3"},
    {"C22", 1017, "e2e4e7e5d2d4e5d4d1d4b8c6d4e3f7f5"},
    {"C22", 1016, "e2e4e7e5d2d4e5d4d1d4b8c6d4e3f8b4c2c3b4e7"},
    {"C22", 1018, "e2e4e7e5d2d4e5d4d1d4b8c6d4e3g8f6"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4f1c4"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4f1d3"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4f2f4"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4g1f3"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4g1f3c7c5"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4g1f3c7c5f1c4"},
    {"C21", 1015, "e2e4e7e5d2d4e5d4g1f3f8c5c2c3"},
    {"C20", 45, "e2e4e7e5e1e2"},
    {"C20", 668, "e2e4e7e5f1b5"},
    {"C20", 668, "e2e4e7e5f1b5f8c5b2b4"},
    {"C20", 669, "e2e4e7e5f1b5g8f6d2d4"},
    {"C23", 191, "e2e4e7e5f1c4"},
    {"C23", 191, "e2e4e7e5f1c4b7b5c4b5c7c6"},
    {"C23", 191, "e2e4e7e5f1c4b7b5c4b5f7f5"},
    {"C30", 565, "e2e4e7e5f1c4b8c6b1c3g8f6d2d3f8c5f2f4d7d6g1f3c8g4h2h3g4f3d1f3e5f4"},
    {"C23", 191, "e2e4e7e5f1c4c7c6"},
    {"C23", 191, "e2e4e7e5f1c4d7d5"},
    {"C23", 191, "e2e4e7e5f1c4f7f5"},
    {"C23", 191, "e2e4e7e5f1c4f7f5d2d3"},
    {"C23", 191, "e2e4e7e5f1c4f8c5"},
    {"C23", 191, "e2e4e7e5f1c4f8c5b2b4"},
    {"C23", 191, "e2e4e7e5f1c4f8c5b2b4c5b4c2c3"},
    {"C23", 191, "e2e4e7e5f1c4f8c5b2b4c5b4f2f4"},
    {"C23", 191, "e2e4e7e5f1c4f8c5c2c3"},
    {"C23", 191, "e2e4e7e5f1c4f8c5c2c3d7d5"},
    {"C23", 191, "e2e4e7e5f1c4f8c5c2c3d7d5c4d5g8f6"},
    {"C23", 191, "e2e4e7e5f1c4f8c5c2c3d8g5"},
    {"C23", 191, "e2e4e7e5f1c4f8c5d1e2"},
    {"C23", 191, "e2e4e7e5f1c4f8c5d1e2g8f6f2f4"},
    {"C23", 191, "e2e4e7e5f1c4f8c5d2d4"},
    {"C23", 191, "e2e4e7e5f1c4f8c5f2f4"},
    {"C24", 192, "e2e4e7e5f1c4g8f6"},
    {"C26", 192, "e2e4e7e5f1c4g8f6b1c3b7b5"},
    {"C24", 194, "e2e4e7e5f1c4g8f6d2d3b8c6b1c3"},
    {"C24", 192, "e2e4e7e5f1c4g8f6d2d3c7c6"},
    {"C24", 192, "e2e4e7e5f1c4g8f6d2d3f8e7g1f3e8g8"},
    {"C24", 192, "e2e4e7e5f1c4g8f6d2d4"},
    {"C24", 192, "e2e4e7e5f1c4g8f6d2d4e5d4c2c3"},
    {"C43", 195, "e2e4e7e5f1c4g8f6d2d4e5d4g1f3"},
    {"C24", 193, "e2e4e7e5f1c4g8f6f2f4"},
    {"C24", 192, "e2e4e7e5f1c4g8f6g1e2f6e4e2c3"},
    {"C20", 182, "e2e4e7e5f1d3"},
    {"C20", 182, "e2e4e7e5f2f3"},
    {"C20", 182, "e2e4e7e5f2f3g8f6b1c3"},
    {"C30", 532, "e2e4e7e5f2f4"},
    {"C30", 564, "e2e4e7e5f2f4b8c6"},
    {"C30", 564, "e2e4e7e5f2f4b8c6g1f3f7f5"},
    {"C30", 564, "e2e4e7e5f2f4b8c6g1f3g7g5"},
    {"C30", 564, "e2e4e7e5f2f4b8c6g1f3g7g5f4g5h7h6"},
    {"C31", 568, "e2e4e7e5f2f4d7d5"},
    {"C31", 568, "e2e4e7e5f2f4d7d5b1c3"},
    {"C31", 125, "e2e4e7e5f2f4d7d5b1c3d5e4c3e4"},
    {"C31", 568, "e2e4e7e5f2f4d7d5d2d4"},
    {"C31", 574, "e2e4e7e5f2f4d7d5e4d5"},
    {"C31", 568, "e2e4e7e5f2f4d7d5e4d5c7c6"},
    {"C31", 568, "e2e4e7e5f2f4d7d5e4d5c7c6d5c6f8c5"},
    {"C31", 568, "e2e4e7e5f2f4d7d5e4d5e5e4"},
    {"C31", 571, "e2e4e7e5f2f4d7d5e4d5e5e4b1c3g8f6d1e2"},
    {"C31", 568, "e2e4e7e5f2f4d7d5e4d5e5e4d2d3"},
    {"C32", 573, "e2e4e7e5f2f4d7d5e4d5e5e4d2d3g8f6d3e4f6e4d1e2d8d5b1d2f7f5g2g4"},
    {"C32", 570, "e2e4e7e5f2f4d7d5e4d5e5e4d2d3g8f6d3e4f6e4g1f3f8c5d1e2c5f2e1d1d8d5f3d2"},
    {"C32", 572, "e2e4e7e5f2f4d7d5e4d5e5e4d2d3g8f6d3e4f6e4g1f3f8c5d1e2c8f5g2g4e8g8"},
    {"C31", 568, "e2e4e7e5f2f4d7d5e4d5e5e4f1b5"},
    {"C31", 568, "e2e4e7e5f2f4d7d5e4d5e5f4"},
    {"C31", 568, "e2e4e7e5f2f4d7d5e4d5f8c5"},
    {"C31", 569, "e2e4e7e5f2f4d7d5g1f3"},
    {"C30", 564, "e2e4e7e5f2f4d8f6"},
    {"C30", 564, "e2e4e7e5f2f4d8f6b1c3f6f4d2d4"},
    {"C30", 564, "e2e4e7e5f2f4d8h4"},
    {"C30", 564, "e2e4e7e5f2f4d8h4g2g3"},
    {"C30", 564, "e2e4e7e5f2f4d8h4g2g3h4e7"},
    {"C33", 685, "e2e4e7e5f2f4e5f4"},
    {"C33", 685, "e2e4e7e5f2f4e5f4b1c3"},
    {"C33", 685, "e2e4e7e5f2f4e5f4b2b3"},
    {"C33", 685, "e2e4e7e5f2f4e5f4d1e2"},
    {"C33", 685, "e2e4e7e5f2f4e5f4d1f3"},
    {"C33", 685, "e2e4e7e5f2f4e5f4d1g4"},
    {"C33", 685, "e2e4e7e5f2f4e5f4d1h5"},
    {"C33", 685, "e2e4e7e5f2f4e5f4d2d4"},
    {"C33", 685, "e2e4e7e5f2f4e5f4e1f2"},
    {"C33", 685, "e2e4e7e5f2f4e5f4f1b5"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4"},
    {"C33", 704, "e2e4e7e5f2f4e5f4f1c4b7b5"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4b8c6"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4c7c6"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d7d5"},
    {"C33", 702, "e2e4e7e5f2f4e5f4f1c4d7d5c4d5c7c6"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d7d5c4d5g8f6"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1b7b5"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1b8c6"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1d7d6"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1f8c5"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1g7g5"},
    {"C33", 700, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1g7g5b1c3f8g7d2d4g8e7g2g3"},
    {"C33", 700, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1g7g5b1c3f8g7g2g3"},
    {"C33", 708, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1g7g5d1f3"},
    {"C33", 708, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1g8e7b1c3g7g5d2d4f8g7"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4d8h4e1f1g8f6"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4f7f5"},
    {"C33", 699, "e2e4e7e5f2f4e5f4f1c4g7g5"},
    {"C33", 707, "e2e4e7e5f2f4e5f4f1c4g8e7"},
    {"C33", 706, "e2e4e7e5f2f4e5f4f1c4g8f6"},
    {"C33", 703, "e2e4e7e5f2f4e5f4f1c4g8f6b1c3"},
    {"C33", 705, "e2e4e7e5f2f4e5f4f1c4g8f6b1c3c7c6"},
    {"C33", 701, "e2e4e7e5f2f4e5f4f1c4g8f6b1c3f8b4e4e5"},
    {"C33", 685, "e2e4e7e5f2f4e5f4f1d3"},
    {"C33", 685, "e2e4e7e5f2f4e5f4f1e2"},
    {"C33", 685, "e2e4e7e5f2f4e5f4f1e2f7f5e4f5d7d6"},
    {"C33", 685, "e2e4e7e5f2f4e5f4g1e2"},
    {"C34", 698, "e2e4e7e5f2f4e5f4g1f3"},
    {"C34", 698, "e2e4e7e5f2f4e5f4g1f3b8c6"},
    {"C25", 74, "e2e4e7e5f2f4e5f4g1f3b8c6b1c3g7g5h2h4g5g4f3g5h7h6g5f7e8f7d2d4"},
    {"C37", 698, "e2e4e7e5f2f4e5f4g1f3b8c6f1c4g7g5"},
    {"C36", 698, "e2e4e7e5f2f4e5f4g1f3d7d5"},
    {"C36", 698, "e2e4e7e5f2f4e5f4g1f3d7d5e4d5"},
    {"C36", 710, "e2e4e7e5f2f4e5f4g1f3d7d5e4d5g8f6"},
    {"C36", 711, "e2e4e7e5f2f4e5f4g1f3d7d5e4d5g8f6f1b5c7c6d5c6b7c6b5c4f6d5"},
    {"C34", 714, "e2e4e7e5f2f4e5f4g1f3d7d6"},
    {"C34", 714, "e2e4e7e5f2f4e5f4g1f3d7d6b2b4"},
    {"C34", 715, "e2e4e7e5f2f4e5f4g1f3d7d6d2d4g8f6f1d3"},
    {"C34", 688, "e2e4e7e5f2f4e5f4g1f3d7d6f1c4h7h6d2d4g7g5h2h4f8g7"},
    {"C34", 698, "e2e4e7e5f2f4e5f4g1f3f7f5"},
    {"C35", 713, "e2e4e7e5f2f4e5f4g1f3f8e7"},
    {"C35", 713, "e2e4e7e5f2f4e5f4g1f3f8e7f1c4g8f6"},
    {"C34", 698, "e2e4e7e5f2f4e5f4g1f3g7g5"},
    {"C37", 698, "e2e4e7e5f2f4e5f4g1f3g7g5b1c3"},
    {"C37", 693, "e2e4e7e5f2f4e5f4g1f3g7g5d2d4"},
    {"C37", 698, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4"},
    {"C38", 698, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4f8g7"},
    {"C38", 687, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4f8g7e1g1"},
    {"C38", 697, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4f8g7h2h4"},
    {"C38", 688, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4f8g7h2h4h7h6d2d4d7d6b1c3c7c6h4g5h6g5h1h8g7h8f3e5"},
    {"C37", 692, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4e1g1"},
    {"C37", 709, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4e1g1g4f3d1f3d8f6b1c3"},
    {"C37", 709, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4e1g1g4f3d1f3d8f6c4f7e8f7d2d4f6d4c1e3d4f6b1c3f4e3"},
    {"C37", 709, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4e1g1g4f3d1f3d8f6e4e5f6e5c4f7"},
    {"C37", 709, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4e1g1g4f3d1f3d8f6e4e5f6e5d2d3f8h6b1c3g8e7c1d2b8c6a1e1"},
    {"C37", 694, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4f3e5"},
    {"C37", 695, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4f3e5d8h4e1f1f4f3"},
    {"C37", 696, "e2e4e7e5f2f4e5f4g1f3g7g5f1c4g5g4f3e5d8h4e1f1g8h6d2d4d7d6"},
    {"C39", 698, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4"},
    {"C39", 689, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3e5"},
    {"C39", 691, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3e5f8e7"},
    {"C39", 690, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3e5g8f6"},
    {"C39", 686, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3g5"},
    {"C39", 689, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3g5h7h6g5f7"},
    {"C39", 686, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3g5h7h6g5f7e8f7b1c3"},
    {"C39", 686, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3g5h7h6g5f7e8f7d1g4g8f6g4f4f8d6"},
    {"C39", 686, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3g5h7h6g5f7e8f7d2d4"},
    {"C39", 686, "e2e4e7e5f2f4e5f4g1f3g7g5h2h4g5g4f3g5h7h6g5f7e8f7f1c4"},
    {"C34", 698, "e2e4e7e5f2f4e5f4g1f3g8e7"},
    {"C34", 716, "e2e4e7e5f2f4e5f4g1f3g8f6"},
    {"C34", 698, "e2e4e7e5f2f4e5f4g1f3h7h5"},
    {"C34", 712, "e2e4e7e5f2f4e5f4g1f3h7h6"},
    {"C38", 697, "e2e4e7e5f2f4e5f4g1f3h7h6f1c4d7d6d2d4g7g5h2h4f8g7d1d3"},
    {"C33", 685, "e2e4e7e5f2f4e5f4g1h3"},
    {"C33", 685, "e2e4e7e5f2f4e5f4g2g3"},
    {"C33", 685, "e2e4e7e5f2f4e5f4h2h4"},
    {"C30", 564, "e2e4e7e5f2f4f7f5"},
    {"C30", 564, "e2e4e7e5f2f4f7f5e4f5d8h4"},
    {"C30", 564, "e2e4e7e5f2f4f7f5e4f5e5f4d1h5e8e7"},
    {"C30", 564, "e2e4e7e5f2f4f7f5e4f5f8c5"},
    {"C30", 564, "e2e4e7e5f2f4f7f6f4e5b8c6"},
    {"C30", 565, "e2e4e7e5f2f4f8c5"},
    {"C30", 565, "e2e4e7e5f2f4f8c5d1h5"},
    {"C30", 567, "e2e4e7e5f2f4f8c5g1f3d7d6b1c3b8d7"},
    {"C30", 565, "e2e4e7e5f2f4f8c5g1f3d7d6b2b4"},
    {"C30", 565, "e2e4e7e5f2f4f8c5g1f3d7d6c2c3"},
    {"C30", 565, "e2e4e7e5f2f4f8c5g1f3d7d6c2c3f7f5"},
    {"C30", 566, "e2e4e7e5f2f4f8c5g1f3d7d6c2c3f7f5f4e5d6e5d2d4e5d4f1c4"},
    {"C30", 565, "e2e4e7e5f2f4f8c5g1f3d7d6f4e5"},
    {"C30", 565, "e2e4e7e5f2f4f8c5g1f3g7g5"},
    {"C30", 564, "e2e4e7e5f2f4g7g5"},
    {"C30", 564, "e2e4e7e5f2f4g8f6"},
    {"C20", 182, "e2e4e7e5g1e2"},
    {"C40", 188, "e2e4e7e5g1f3"},
    {"C44", 189, "e2e4e7e5g1f3b8c6"},
    {"C46", 196, "e2e4e7e5g1f3b8c6b1c3"},
    {"C46", 196, "e2e4e7e5g1f3b8c6b1c3f7f5"},
    {"C46", 196, "e2e4e7e5g1f3b8c6b1c3f8b4"},
    {"C46", 197, "e2e4e7e5g1f3b8c6b1c3f8b4c3d5g8f6"},
    {"C46", 198, "e2e4e7e5g1f3b8c6b1c3g7g6"},
    {"C47", 216, "e2e4e7e5g1f3b8c6b1c3g8f6"},
    {"C47", 216, "e2e4e7e5g1f3b8c6b1c3g8f6a2a3"},
    {"C47", 216, "e2e4e7e5g1f3b8c6b1c3g8f6c3d5"},
    {"C47", 227, "e2e4e7e5g1f3b8c6b1c3g8f6d2d4"},
    {"C47", 227, "e2e4e7e5g1f3b8c6b1c3g8f6d2d4e5d4"},
    {"C47", 228, "e2e4e7e5g1f3b8c6b1c3g8f6d2d4e5d4c3d5"},
    {"C47", 229, "e2e4e7e5g1f3b8c6b1c3g8f6d2d4e5d4f3d4f8b4d4c6b7c6f1d3d7d5e4d5e8g8e1g1"},
    {"C48", 218, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5"},
    {"C48", 221, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5a7a6b5c6d7c6f3e5f6e4c3e4d8d4e1g1d4e5f1e1c8e6d2d4e5d5"},
    {"C48", 220, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5c6d4"},
    {"C49", 223, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5f8b4"},
    {"C49", 219, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5f8b4e1g1e8g8b5c6"},
    {"C49", 222, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5f8b4e1g1e8g8d2d3b4c3b2c3d7d6f1e1"},
    {"C49", 225, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5f8b4e1g1e8g8d2d3d7d6"},
    {"C48", 224, "e2e4e7e5g1f3b8c6b1c3g8f6f1b5f8c5"},
    {"C47", 217, "e2e4e7e5g1f3b8c6b1c3g8f6f3e5"},
    {"C47", 216, "e2e4e7e5g1f3b8c6b1c3g8f6g2g3"},
    {"C44", 182, "e2e4e7e5g1f3b8c6b2b4"},
    {"C44", 154, "e2e4e7e5g1f3b8c6c2c3"},
    {"C44", 154, "e2e4e7e5g1f3b8c6c2c3d7d5d1a4c8d7"},
    {"C44", 157, "e2e4e7e5g1f3b8c6c2c3d7d5d1a4f7f6"},
    {"C44", 154, "e2e4e7e5g1f3b8c6c2c3d7d5d1a4g8f6"},
    {"C44", 158, "e2e4e7e5g1f3b8c6c2c3d7d5f1b5"},
    {"C44", 159, "e2e4e7e5g1f3b8c6c2c3d7d5f1b5d5e4f3e5d8d5d1a4"},
    {"C44", 154, "e2e4e7e5g1f3b8c6c2c3f7f5"},
    {"C44", 156, "e2e4e7e5g1f3b8c6c2c3f8e7"},
    {"C44", 155, "e2e4e7e5g1f3b8c6c2c3g8e7"},
    {"C44", 160, "e2e4e7e5g1f3b8c6c2c3g8f6"},
    {"C44", 160, "e2e4e7e5g1f3b8c6c2c3g8f6d2d3"},
    {"C44", 160, "e2e4e7e5g1f3b8c6c2c3g8f6d2d3d7d5"},
    {"C44", 160, "e2e4e7e5g1f3b8c6c2c3g8f6f1c4"},
    {"C44", 182, "e2e4e7e5g1f3b8c6c2c4"},
    {"C44", 230, "e2e4e7e5g1f3b8c6c2c4g8f6f3e5"},
    {"C44", 533, "e2e4e7e5g1f3b8c6d2d3f7f5e4f5"},
    {"C44", 1020, "e2e4e7e5g1f3b8c6d2d4"},
    {"C44", 1020, "e2e4e7e5g1f3b8c6d2d4c6d4"},
    {"C44", 1020, "e2e4e7e5g1f3b8c6d2d4e5d4"},
    {"C44", 1029, "e2e4e7e5g1f3b8c6d2d4e5d4c2c3"},
    {"C44", 1030, "e2e4e7e5g1f3b8c6d2d4e5d4c2c3d4c3b1c3f8b4"},
    {"C44", 1035, "e2e4e7e5g1f3b8c6d2d4e5d4c2c3d7d5"},
    {"C44", 1020, "e2e4e7e5g1f3b8c6d2d4e5d4f1b5"},
    {"C44", 1033, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4"},
    {"C44", 1033, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4f8b4"},
    {"C44", 1033, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4f8c5"},
    {"C56", 506, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4f8c5e1g1g8f6e4e5d7d5e5f6d5c4f1e1c8e6f3g5g7g6"},
    {"C56", 523, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1d7d6"},
    {"C56", 523, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1f6e4f1e1d7d5b1c3"},
    {"C56", 504, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1f6e4f1e1d7d5c4d5d8d5b1c3d5a5c3e4c8e6c1g5h7h6g5h4g7g5e4f6e8e7b2b4"},
    {"C56", 524, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1f8c5"},
    {"C56", 506, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1f8c5e4e5"},
    {"C56", 524, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1f8c5e4e5d7d5e5f6d5c4f1e1c8e6f3g5d8d5b1c3d5f5c3e4"},
    {"C56", 524, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1f8c5e4e5f6g4"},
    {"C56", 523, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e1g1f8e7"},
    {"C44", 1034, "e2e4e7e5g1f3b8c6d2d4e5d4f1c4g8f6e4e5"},
    {"C45", 1020, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4"},
    {"C45", 1026, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4d8h4"},
    {"C45", 1021, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4d8h4d4b5"},
    {"C45", 1024, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4d8h4d4f5"},
    {"C45", 1020, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4f8b4"},
    {"C45", 1031, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4f8c5"},
    {"C45", 1032, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4f8c5c1e3d8f6c2c3g8e7d1d2"},
    {"C45", 1022, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4f8c5c1e3d8f6c2c3g8e7f1b5"},
    {"C45", 1025, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4f8c5d4b3c5b4"},
    {"C45", 1028, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4g8f6"},
    {"C45", 1027, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4g8f6d4c6b7c6b1d2"},
    {"C45", 1023, "e2e4e7e5g1f3b8c6d2d4e5d4f3d4g8f6d4c6b7c6e4e5"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5a7a5"},
    {"C70", 450, "e2e4e7e5g1f3b8c6f1b5a7a6"},
    {"C70", 450, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4b7b5"},
    {"C70", 459, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4b7b5a4b3c6a5"},
    {"C70", 450, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4c6d4"},
    {"C71", 461, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4d7d6"},
    {"C72", 433, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4d7d6e1g1c8d7c2c3g8f6d2d4f8e7b1d2e8g8f1e1d7e8"},
    {"C70", 450, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4f7f5"},
    {"C70", 450, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4f8b4"},
    {"C70", 460, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4f8c5"},
    {"C70", 456, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g7g6"},
    {"C70", 457, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8e7"},
    {"C77", 454, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6b1c3"},
    {"C86", 434, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6d1e2f8e7e1g1b7b5a4b3e8g8c2c3d7d5d2d3"},
    {"C77", 452, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6d2d3"},
    {"C77", 453, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6d2d4"},
    {"C78", 451, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1b7b5a4b3c8b7"},
    {"C78", 458, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1b7b5a4b3f8c5"},
    {"C79", 483, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1d7d6a4c6b7c6d2d4c8g4"},
    {"C79", 484, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1d7d6a4c6b7c6d2d4f6e4f1e1f7f5d4e5d6d5b1c3"},
    {"C80", 467, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4"},
    {"C80", 455, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d1e2"},
    {"C80", 472, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c6e7"},
    {"C80", 474, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6"},
    {"C80", 470, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6b1d2"},
    {"C80", 473, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6b1d2e4c5c2c3d5d4f3g5"},
    {"C83", 476, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6b1d2e4c5c2c3f8e7"},
    {"C82", 469, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6c2c3e4c5"},
    {"C82", 475, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6c2c3f8c5"},
    {"C82", 477, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6c2c3f8c5b1d2"},
    {"C82", 471, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6c2c3f8c5b1d2e8g8b3c2e4f2"},
    {"C83", 476, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6c2c3f8e7"},
    {"C81", 468, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4b7b5a4b3d7d5d4e5c8e6d1e2"},
    {"C80", 478, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4e5d4"},
    {"C83", 476, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f6e4d2d4f8e7f1e1b7b5a4b3d7d5d4e5c8e6c2c3"},
    {"C84", 433, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7"},
    {"C85", 443, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7a4c6"},
    {"C86", 434, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7d1e2"},
    {"C84", 435, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7d2d4"},
    {"C91", 437, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8d2d4c8g4"},
    {"C96", 442, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8h2h3c6a5"},
    {"C96", 440, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8h2h3c6a5b3c2c7c5d2d4f6d7"},
    {"C94", 439, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8h2h3c6b8"},
    {"C92", 445, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8h2h3c8b7"},
    {"C92", 438, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8h2h3f6d7"},
    {"C92", 444, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8h2h3f8e8"},
    {"C93", 441, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3d7d6c2c3e8g8h2h3h7h6"},
    {"C89", 419, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3e8g8c2c3d7d5"},
    {"C89", 421, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3e8g8c2c3d7d5e4d5f6d5f3e5c6e5e1e5c7c6"},
    {"C89", 420, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1b7b5a4b3e8g8c2c3d7d5e4d5f6d5f3e5c6e5e1e5c7c6d2d4"},
    {"C87", 436, "e2e4e7e5g1f3b8c6f1b5a7a6b5a4g8f6e1g1f8e7f1e1d7d6"},
    {"C68", 479, "e2e4e7e5g1f3b8c6f1b5a7a6b5c6"},
    {"C68", 479, "e2e4e7e5g1f3b8c6f1b5a7a6b5c6b7c6"},
    {"C68", 481, "e2e4e7e5g1f3b8c6f1b5a7a6b5c6d7c6b1c3"},
    {"C68", 480, "e2e4e7e5g1f3b8c6f1b5a7a6b5c6d7c6d2d4e5d4d1d4d8d4f3d4c8d7"},
    {"C68", 480, "e2e4e7e5g1f3b8c6f1b5a7a6b5c6d7c6d2d4e5d4d1d4d8d4f3d4f8d6"},
    {"C69", 482, "e2e4e7e5g1f3b8c6f1b5a7a6b5c6d7c6e1g1"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5b7b6"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5c6a5"},
    {"C60", 427, "e2e4e7e5g1f3b8c6f1b5c6b8"},
    {"C61", 446, "e2e4e7e5g1f3b8c6f1b5c6d4"},
    {"C61", 447, "e2e4e7e5g1f3b8c6f1b5c6d4f3d4e5d4e1g1g8e7"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5d7d5"},
    {"C62", 462, "e2e4e7e5g1f3b8c6f1b5d7d6"},
    {"C62", 462, "e2e4e7e5g1f3b8c6f1b5d7d6d2d4"},
    {"C62", 463, "e2e4e7e5g1f3b8c6f1b5d7d6d2d4c8d7b1c3g8f6b5c6"},
    {"C66", 422, "e2e4e7e5g1f3b8c6f1b5d7d6d2d4c8d7b1c3g8f6e1g1f8e7f1e1e8g8"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5d8e7"},
    {"C63", 429, "e2e4e7e5g1f3b8c6f1b5f7f5"},
    {"C63", 429, "e2e4e7e5g1f3b8c6f1b5f7f5b1c3"},
    {"C63", 431, "e2e4e7e5g1f3b8c6f1b5f7f5b1c3f5e4c3e4d7d5f3e5d5e4e5c6d8g5"},
    {"C63", 430, "e2e4e7e5g1f3b8c6f1b5f7f5b1c3f5e4c3e4g8f6"},
    {"C63", 432, "e2e4e7e5g1f3b8c6f1b5f7f5b5c6"},
    {"C63", 429, "e2e4e7e5g1f3b8c6f1b5f7f5d2d4"},
    {"C63", 429, "e2e4e7e5g1f3b8c6f1b5f7f5e4f5"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5f7f6"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5f8b4"},
    {"C64", 464, "e2e4e7e5g1f3b8c6f1b5f8c5"},
    {"C64", 464, "e2e4e7e5g1f3b8c6f1b5f8c5b2b4"},
    {"C64", 466, "e2e4e7e5g1f3b8c6f1b5f8c5c2c3"},
    {"C64", 465, "e2e4e7e5g1f3b8c6f1b5f8c5c2c3c5b6"},
    {"C64", 466, "e2e4e7e5g1f3b8c6f1b5f8c5c2c3d7d5"},
    {"C64", 466, "e2e4e7e5g1f3b8c6f1b5f8c5c2c3d8e7"},
    {"C64", 466, "e2e4e7e5g1f3b8c6f1b5f8c5c2c3f7f5"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5f8e7"},
    {"C60", 418, "e2e4e7e5g1f3b8c6f1b5g7g5"},
    {"C60", 428, "e2e4e7e5g1f3b8c6f1b5g7g6"},
    {"C76", 461, "e2e4e7e5g1f3b8c6f1b5g7g6c2c3a7a6b5a4d7d6d2d4c8d7"},
    {"C60", 428, "e2e4e7e5g1f3b8c6f1b5g7g6c2c3f7f5"},
    {"C60", 448, "e2e4e7e5g1f3b8c6f1b5g7g6d2d4e5d4f3d4f8g7c1e3g8e7b1c3e8g8d1d2d7d5"},
    {"C60", 448, "e2e4e7e5g1f3b8c6f1b5g8e7"},
    {"C60", 449, "e2e4e7e5g1f3b8c6f1b5g8e7b1c3g7g6"},
    {"C65", 422, "e2e4e7e5g1f3b8c6f1b5g8f6"},
    {"C65", 422, "e2e4e7e5g1f3b8c6f1b5g8f6d2d3"},
    {"C65", 422, "e2e4e7e5g1f3b8c6f1b5g8f6d2d3c6e7"},
    {"C65", 422, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1"},
    {"C66", 422, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1d7d6"},
    {"C67", 422, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f6e4"},
    {"C67", 426, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f6e4d2d4e4d6"},
    {"C67", 423, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f6e4d2d4e4d6b5c6d7c6d4e5d6f5d1d8e8d8"},
    {"C67", 424, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f6e4d2d4f8e7"},
    {"C67", 425, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f6e4d2d4f8e7d1e2e4d6b5c6b7c6d4e5d6b7c2c4"},
    {"C65", 422, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f6g4"},
    {"C65", 422, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f8c5"},
    {"C65", 464, "e2e4e7e5g1f3b8c6f1b5g8f6e1g1f8c5c2c3"},
    {"C65", 422, "e2e4e7e5g1f3b8c6f1b5g8f6f3e5"},
    {"C50", 485, "e2e4e7e5g1f3b8c6f1c4"},
    {"C50", 488, "e2e4e7e5g1f3b8c6f1c4c6d4"},
    {"C50", 485, "e2e4e7e5g1f3b8c6f1c4d7d6"},
    {"C50", 485, "e2e4e7e5g1f3b8c6f1c4f7f5"},
    {"C50", 501, "e2e4e7e5g1f3b8c6f1c4f8c5"},
    {"C50", 226, "e2e4e7e5g1f3b8c6f1c4f8c5b1c3g8f6"},
    {"C50", 500, "e2e4e7e5g1f3b8c6f1c4f8c5b1c3g8f6e1g1e8g8"},
    {"C51", 491, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4"},
    {"C51", 491, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4b7b5"},
    {"C51", 522, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4"},
    {"C52", 498, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4a5"},
    {"C52", 492, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4a5d2d4d7d6d1b3"},
    {"C52", 494, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4a5d2d4d7d6d1b3d8d7d4e5d6e5e1g1a5b6c1a3c6a5f3e5"},
    {"C52", 499, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4a5e1g1d7d6d2d4a5b6"},
    {"C51", 491, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4c5"},
    {"C51", 496, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4c5d2d4e5d4e1g1d7d6c3d4c5b6b1c3c6a5c1g5f7f6g5e3"},
    {"C51", 497, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4c5d2d4e5d4e1g1d7d6c3d4c5b6d4d5c6a5c1b2"},
    {"C51", 495, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4c5d2d4e5d4e1g1d7d6c3d4c5b6d4d5c6a5c1b2g8e7"},
    {"C51", 491, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4d6"},
    {"C51", 493, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4e7"},
    {"C51", 491, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b4c2c3b4f8"},
    {"C51", 520, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b6"},
    {"C51", 521, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4c5b6a2a4a7a6b1c3"},
    {"C51", 491, "e2e4e7e5g1f3b8c6f1c4f8c5b2b4d7d5"},
    {"C53", 514, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3"},
    {"C53", 519, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3d8e7"},
    {"C53", 516, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3d8e7d2d4c5b6e1g1d7d6a2a4a7a6h2h3g8f6f1e1"},
    {"C54", 514, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6"},
    {"C54", 518, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d3"},
    {"C54", 515, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4"},
    {"C54", 517, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4b2b4"},
    {"C54", 517, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4"},
    {"C54", 501, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4b1c3"},
    {"C54", 517, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4b1c3f6e4e1g1b4c3"},
    {"C54", 503, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4b1c3f6e4e1g1b4c3b2c3d7d5c1a3"},
    {"C54", 501, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4b1c3f6e4e1g1b4c3d4d5c3f6f1e1c6e7e1e4d7d6c1g5f6g5f3g5e8g8g5h7"},
    {"C54", 517, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4b1c3f6e4e1g1e4c3"},
    {"C54", 501, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4b1c3f6e4e1g1e4c3b2c3b4c3c1a3"},
    {"C54", 502, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4b1c3f6e4e1g1e4c3b2c3b4c3d1b3d7d5"},
    {"C54", 501, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4c1d2f6e4d2b4c6b4c4f7e8f7d1b3d7d5f3e5f7f6f2f3"},
    {"C54", 501, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4c3d4c5b4e1f1"},
    {"C56", 523, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4e1g1"},
    {"C54", 517, "e2e4e7e5g1f3b8c6f1c4f8c5c2c3g8f6d2d4e5d4e4e5"},
    {"C50", 501, "e2e4e7e5g1f3b8c6f1c4f8c5c4f7"},
    {"C50", 500, "e2e4e7e5g1f3b8c6f1c4f8c5d2d3"},
    {"C50", 500, "e2e4e7e5g1f3b8c6f1c4f8c5d2d3f7f5"},
    {"C50", 490, "e2e4e7e5g1f3b8c6f1c4f8c5d2d4"},
    {"C50", 514, "e2e4e7e5g1f3b8c6f1c4f8c5e1g1g8f6c2c3"},
    {"C54", 518, "e2e4e7e5g1f3b8c6f1c4f8c5e1g1g8f6d2d3a7a5c2c3"},
    {"C54", 518, "e2e4e7e5g1f3b8c6f1c4f8c5e1g1g8f6d2d3d7d6c2c3"},
    {"C54", 518, "e2e4e7e5g1f3b8c6f1c4f8c5e1g1g8f6d2d3e8g8c2c3d7d5"},
    {"C54", 518, "e2e4e7e5g1f3b8c6f1c4f8c5e1g1g8f6d2d3h7h6c2c3"},
    {"C50", 489, "e2e4e7e5g1f3b8c6f1c4f8c5e1g1g8f6d2d4"},
    {"C56", 523, "e2e4e7e5g1f3b8c6f1c4f8c5e1g1g8f6d2d4e5d4e4e5d7d5e5f6d5c4f1e1c8e6f6g7"},
    {"C50", 486, "e2e4e7e5g1f3b8c6f1c4f8e7"},
    {"C44", 1020, "e2e4e7e5g1f3b8c6f1c4f8e7d2d4e5d4"},
    {"C50", 487, "e2e4e7e5g1f3b8c6f1c4f8e7d2d4e5d4c2c3g8f6e4e5f6e4"},
    {"C55", 504, "e2e4e7e5g1f3b8c6f1c4g8f6"},
    {"C47", 226, "e2e4e7e5g1f3b8c6f1c4g8f6b1c3"},
    {"C55", 504, "e2e4e7e5g1f3b8c6f1c4g8f6b1c3f6e4c3e4d7d5"},
    {"C55", 504, "e2e4e7e5g1f3b8c6f1c4g8f6d2d3"},
    {"C50", 500, "e2e4e7e5g1f3b8c6f1c4g8f6d2d3f8c5"},
    {"C55", 504, "e2e4e7e5g1f3b8c6f1c4g8f6d2d3f8e7"},
    {"C56", 504, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4"},
    {"C56", 504, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4d7d6"},
    {"C44", 1033, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4"},
    {"C56", 523, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4e1g1"},
    {"C56", 506, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4e1g1f8c5e4e5d7d5e5f6d5c4f1e1c8e6f3g5d8d5b1c3d5f5c3e4c5f8"},
    {"C56", 506, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4e1g1f8c5e4e5d7d5e5f6d5c4f1e1c8e6f3g5d8d5b1c3d5f5g2g4f5g6c3e4c5b6f2f4e8c8"},
    {"C56", 506, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4e1g1f8c5e4e5f6g4c2c3"},
    {"C56", 524, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4e4e5d7d5c4b5f6e4"},
    {"C56", 504, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4e4e5d7d5c4b5f6e4f3d4f8c5d4c6c5f2e1f1d8h4"},
    {"C56", 504, "e2e4e7e5g1f3b8c6f1c4g8f6d2d4e5d4f3g5"},
    {"C50", 500, "e2e4e7e5g1f3b8c6f1c4g8f6e1g1f8c5b1c3d7d6d2d3"},
    {"C54", 501, "e2e4e7e5g1f3b8c6f1c4g8f6e1g1f8c5d2d4c5d4f3d4c6d4c1g5d7d6f2f4d8e7f4e5d6e5b1c3"},
    {"C54", 501, "e2e4e7e5g1f3b8c6f1c4g8f6e1g1f8c5d2d4c5d4f3d4c6d4c1g5h7h6g5h4g7g5f2f4"},
    {"C57", 505, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5"},
    {"C57", 505, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5d7d5"},
    {"C57", 510, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5d7d5e4d5b7b5"},
    {"C58", 512, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5d7d5e4d5c6a5"},
    {"C59", 509, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5d7d5e4d5c6a5c4b5c7c6d5c6b7c6b5e2h7h6g5h3"},
    {"C58", 508, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5d7d5e4d5c6a5d2d3h7h6g5f3e5e4d1e2a5c4d3c4f8e7"},
    {"C57", 511, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5d7d5e4d5c6d4"},
    {"C57", 507, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5d7d5e4d5f6d5g5f7"},
    {"C57", 505, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5f6e4"},
    {"C57", 513, "e2e4e7e5g1f3b8c6f1c4g8f6f3g5f8c5"},
    {"C50", 485, "e2e4e7e5g1f3b8c6f1c4h7h6"},
    {"C44", 182, "e2e4e7e5g1f3b8c6f1e2"},
    {"C44", 182, "e2e4e7e5g1f3b8c6f1e2g8f6d2d4"},
    {"C44", 417, "e2e4e7e5g1f3b8c6f3e5"},
    {"C44", 182, "e2e4e7e5g1f3b8c6f3e5c6e5d2d4"},
    {"C44", 189, "e2e4e7e5g1f3b8c6g2g3"},
    {"C40", 182, "e2e4e7e5g1f3c7c6"},
    {"C40", 93, "e2e4e7e5g1f3d7d5"},
    {"C40", 93, "e2e4e7e5g1f3d7d5e4d5e5e4"},
    {"C40", 93, "e2e4e7e5g1f3d7d5e4d5f8d6"},
    {"C40", 93, "e2e4e7e5g1f3d7d5f3e5d5e4f1c4d8g5"},
    {"C41", 394, "e2e4e7e5g1f3d7d6"},
    {"C41", 394, "e2e4e7e5g1f3d7d6d2d4"},
    {"C41", 400, "e2e4e7e5g1f3d7d6d2d4b8d7"},
    {"C41", 396, "e2e4e7e5g1f3d7d6d2d4b8d7b1c3g8f6g2g4"},
    {"C41", 401, "e2e4e7e5g1f3d7d6d2d4b8d7f1c4c7c6b1c3"},
    {"C41", 400, "e2e4e7e5g1f3d7d6d2d4b8d7f1c4d7b6"},
    {"C41", 403, "e2e4e7e5g1f3d7d6d2d4c8d7"},
    {"C41", 394, "e2e4e7e5g1f3d7d6d2d4c8g4d4e5b8d7"},
    {"C41", 407, "e2e4e7e5g1f3d7d6d2d4e5d4"},
    {"C41", 407, "e2e4e7e5g1f3d7d6d2d4e5d4c2c3"},
    {"C41", 407, "e2e4e7e5g1f3d7d6d2d4e5d4d1d4c8d7"},
    {"C41", 402, "e2e4e7e5g1f3d7d6d2d4e5d4f1c4"},
    {"C41", 407, "e2e4e7e5g1f3d7d6d2d4e5d4f3d4"},
    {"C41", 395, "e2e4e7e5g1f3d7d6d2d4e5d4f3d4d6d5e4d5"},
    {"C41", 397, "e2e4e7e5g1f3d7d6d2d4e5d4f3d4g7g6"},
    {"C41", 407, "e2e4e7e5g1f3d7d6d2d4e5d4f3d4g8f6"},
    {"C41", 405, "e2e4e7e5g1f3d7d6d2d4f7f5"},
    {"C41", 406, "e2e4e7e5g1f3d7d6d2d4f7f5b1c3"},
    {"C41", 404, "e2e4e7e5g1f3d7d6d2d4f7f5f1c4e5d4f3g5g8h6g5h7"},
    {"C41", 398, "e2e4e7e5g1f3d7d6d2d4g8f6"},
    {"C41", 396, "e2e4e7e5g1f3d7d6d2d4g8f6b1c3b8d7"},
    {"C41", 398, "e2e4e7e5g1f3d7d6d2d4g8f6d4e5"},
    {"C41", 398, "e2e4e7e5g1f3d7d6d2d4g8f6f1c4"},
    {"C41", 398, "e2e4e7e5g1f3d7d6d2d4g8f6f3g5"},
    {"C41", 394, "e2e4e7e5g1f3d7d6f1c4"},
    {"C41", 404, "e2e4e7e5g1f3d7d6f1c4f7f5"},
    {"C41", 394, "e2e4e7e5g1f3d7d6f1c4f8e7"},
    {"C41", 399, "e2e4e7e5g1f3d7d6f1c4f8e7c2c3"},
    {"C40", 312, "e2e4e7e5g1f3d8e7"},
    {"C40", 185, "e2e4e7e5g1f3d8e7f1c4f7f5"},
    {"C40", 182, "e2e4e7e5g1f3d8f6"},
    {"C40", 182, "e2e4e7e5g1f3d8f6f1c4f6g6e1g1"},
    {"C40", 533, "e2e4e7e5g1f3f7f5"},
    {"C40", 533, "e2e4e7e5g1f3f7f5b1c3"},
    {"C40", 533, "e2e4e7e5g1f3f7f5b2b4"},
    {"C40", 533, "e2e4e7e5g1f3f7f5c2c4"},
    {"C40", 533, "e2e4e7e5g1f3f7f5d2d4"},
    {"C40", 717, "e2e4e7e5g1f3f7f5e4f5"},
    {"C40", 533, "e2e4e7e5g1f3f7f5f1c4"},
    {"C40", 533, "e2e4e7e5g1f3f7f5f1c4b7b5"},
    {"C40", 533, "e2e4e7e5g1f3f7f5f1c4f5e4f3e5d7d5"},
    {"C40", 533, "e2e4e7e5g1f3f7f5f1c4f5e4f3e5g8f6"},
    {"C40", 533, "e2e4e7e5g1f3f7f5f1c4g8f6"},
    {"C40", 533, "e2e4e7e5g1f3f7f5f3e5b8c6"},
    {"C40", 533, "e2e4e7e5g1f3f7f5f3e5d8e7"},
    {"C40", 719, "e2e4e7e5g1f3f7f5f3e5d8f6d2d4"},
    {"C40", 718, "e2e4e7e5g1f3f7f5f3e5d8f6d2d4d7d6e5c4f5e4c4e3"},
    {"C40", 717, "e2e4e7e5g1f3f7f5f3e5d8f6e5c4"},
    {"C40", 533, "e2e4e7e5g1f3f7f5g2g4"},
    {"C40", 186, "e2e4e7e5g1f3f7f6"},
    {"C40", 186, "e2e4e7e5g1f3f7f6f3e5d8e7e5f3d7d5"},
    {"C40", 182, "e2e4e7e5g1f3f8c5"},
    {"C40", 182, "e2e4e7e5g1f3f8c5f3e5b8c6"},
    {"C42", 741, "e2e4e7e5g1f3g8f6"},
    {"C42", 747, "e2e4e7e5g1f3g8f6b1c3"},
    {"C48", 220, "e2e4e7e5g1f3g8f6b1c3b8c6f1b5c6d4e1g1"},
    {"C48", 220, "e2e4e7e5g1f3g8f6b1c3b8c6f1b5c6d4f3e5d8e7f2f4"},
    {"C49", 218, "e2e4e7e5g1f3g8f6b1c3b8c6f1b5f8b4e1g1e8g8c3d5f6d5e4d5e5e4"},
    {"C49", 225, "e2e4e7e5g1f3g8f6b1c3b8c6f1b5f8b4e1g1e8g8d2d3d7d6c1g5c8e6"},
    {"C42", 741, "e2e4e7e5g1f3g8f6d1e2b8c6d2d4"},
    {"C43", 755, "e2e4e7e5g1f3g8f6d2d4"},
    {"C43", 758, "e2e4e7e5g1f3g8f6d2d4d7d5"},
    {"C43", 755, "e2e4e7e5g1f3g8f6d2d4e5d4"},
    {"C43", 756, "e2e4e7e5g1f3g8f6d2d4e5d4e4e5f6e4d1d4"},
    {"C43", 757, "e2e4e7e5g1f3g8f6d2d4e5d4e4e5f6e4d1e2"},
    {"C43", 755, "e2e4e7e5g1f3g8f6d2d4f6e4f1d3"},
    {"C43", 755, "e2e4e7e5g1f3g8f6d2d4f6e4f1d3b8c6"},
    {"C42", 748, "e2e4e7e5g1f3g8f6f1c4"},
    {"C27", 191, "e2e4e7e5g1f3g8f6f1c4f6e4b1c3"},
    {"C27", 191, "e2e4e7e5g1f3g8f6f1c4f6e4b1c3d7d5"},
    {"C42", 741, "e2e4e7e5g1f3g8f6f3e5"},
    {"C42", 746, "e2e4e7e5g1f3g8f6f3e5b8c6"},
    {"C42", 754, "e2e4e7e5g1f3g8f6f3e5b8c6e5c6d7c6"},
    {"C42", 741, "e2e4e7e5g1f3g8f6f3e5d7d6"},
    {"C42", 743, "e2e4e7e5g1f3g8f6f3e5d7d6e5c4"},
    {"C42", 741, "e2e4e7e5g1f3g8f6f3e5d7d6e5d3"},
    {"C42", 741, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3"},
    {"C42", 741, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4"},
    {"C42", 742, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4b1c3"},
    {"C42", 749, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4d2d4"},
    {"C42", 752, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4d2d4d6d5f1d3b8c6e1g1f8e7c2c4c6b4c4d5"},
    {"C42", 752, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4d2d4d6d5f1d3b8c6e1g1f8e7c2c4c6b4d3e2"},
    {"C42", 751, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4d2d4d6d5f1d3f8d6e1g1e8g8c2c4c8g4"},
    {"C42", 752, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4d2d4d6d5f1d3f8e7e1g1b8c6f1e1"},
    {"C42", 750, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4d2d4d6d5f1d3f8e7e1g1b8c6f1e1c8g4c2c3f7f5c3c4e7h4"},
    {"C42", 753, "e2e4e7e5g1f3g8f6f3e5d7d6e5f3f6e4d2d4e4f6"},
    {"C42", 745, "e2e4e7e5g1f3g8f6f3e5d7d6e5f7"},
    {"C42", 744, "e2e4e7e5g1f3g8f6f3e5f6e4"},
    {"C42", 744, "e2e4e7e5g1f3g8f6f3e5f6e4d1e2d8e7"},
    {"C00", 950, "e2e4e7e6"},
    {"C00", 950, "e2e4e7e6b1c3"},
    {"C12", 966, "e2e4e7e6b1c3d7d5d2d4g8f6c1g5f8b4e4e5h7h6g5d2b4c3b2c3f6e4d1g4e8f8d2c1"},
    {"C00", 950, "e2e4e7e6b1c3d7d5f2f4"},
    {"C00", 955, "e2e4e7e6b2b3"},
    {"C00", 955, "e2e4e7e6b2b3d7d5c1b2"},
    {"C00", 950, "e2e4e7e6b2b4"},
    {"C00", 950, "e2e4e7e6b2b4f8b4e4e5"},
    {"C00", 950, "e2e4e7e6c2c4"},
    {"C00", 950, "e2e4e7e6c2c4d7d5c4d5e6d5d1b3"},
    {"C00", 989, "e2e4e7e6d1e2"},
    {"C00", 1013, "e2e4e7e6d2d3"},
    {"C00", 1009, "e2e4e7e6d2d3d7d5b1d2g8f6g1f3b8c6f1e2"},
    {"A08", 946, "e2e4e7e6d2d3d7d5b1d2g8f6g1f3c7c5g2g3b8c6f1g2f8e7e1g1e8g8f1e1"},
    {"C00", 1013, "e2e4e7e6d2d3f7f5"},
    {"C00", 1010, "e2e4e7e6d2d4"},
    {"C00", 1010, "e2e4e7e6d2d4a7a6"},
    {"C00", 1010, "e2e4e7e6d2d4a7a6c2c4"},
    {"C00", 1010, "e2e4e7e6d2d4a7a6c2c4b7b5"},
    {"C00", 1010, "e2e4e7e6d2d4a7a6c2c4b7b5c4b5a6b5"},
    {"C00", 1010, "e2e4e7e6d2d4b7b5"},
    {"C00", 1010, "e2e4e7e6d2d4c7c5"},
    {"A43", 264, "e2e4e7e6d2d4c7c5d4d5"},
    {"C00", 1010, "e2e4e7e6d2d4d7d5"},
    {"C10", 975, "e2e4e7e6d2d4d7d5b1c3"},
    {"C11", 977, "e2e4e7e6d2d4d7d5b1c3a7a6g1f3g8f6e4e5f6d7"},
    {"C14", 1000, "e2e4e7e6d2d4d7d5b1c3a7a6g1f3g8f6e4e5f6d7c1g5"},
    {"C10", 988, "e2e4e7e6d2d4d7d5b1c3b8c6"},
    {"C10", 998, "e2e4e7e6d2d4d7d5b1c3c7c5"},
    {"C10", 976, "e2e4e7e6d2d4d7d5b1c3d5e4"},
    {"C10", 976, "e2e4e7e6d2d4d7d5b1c3d5e4c3e4b8d7"},
    {"C10", 976, "e2e4e7e6d2d4d7d5b1c3d5e4c3e4d8d5"},
    {"C10", 976, "e2e4e7e6d2d4d7d5b1c3d5e4c3e4e6e5"},
    {"C15", 956, "e2e4e7e6d2d4d7d5b1c3f8b4"},
    {"C15", 956, "e2e4e7e6d2d4d7d5b1c3f8b4c1d2"},
    {"C15", 963, "e2e4e7e6d2d4d7d5b1c3f8b4e4d5"},
    {"C15", 965, "e2e4e7e6d2d4d7d5b1c3f8b4e4d5e6d5f1d3g8e7d1h5"},
    {"C16", 961, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5"},
    {"C17", 961, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5"},
    {"C17", 960, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4a5"},
    {"C19", 964, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3b8c6g1f3d8a5c1d2g8e7"},
    {"C19", 964, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3b8c6g1f3g8e7"},
    {"C18", 962, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3d8c7"},
    {"C19", 964, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3g8e7a3a4b8c6g1f3"},
    {"C18", 959, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3g8e7d1g4c5d4g4g7"},
    {"C18", 959, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3g8e7d1g4d8c7"},
    {"C19", 964, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3g8e7f1d3b8c6g1f3"},
    {"C19", 964, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5a2a3b4c3b2c3g8e7g1f3"},
    {"C17", 957, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5c7c5c1d2"},
    {"C16", 958, "e2e4e7e6d2d4d7d5b1c3f8b4e4e5d8d7"},
    {"C15", 956, "e2e4e7e6d2d4d7d5b1c3f8b4g1e2"},
    {"C15", 966, "e2e4e7e6d2d4d7d5b1c3f8b4g1e2g8f6c1g5"},
    {"C11", 1000, "e2e4e7e6d2d4d7d5b1c3g8f6"},
    {"C11", 987, "e2e4e7e6d2d4d7d5b1c3g8f6c1e3"},
    {"C12", 1000, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5"},
    {"C13", 1002, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5d5e4"},
    {"C12", 966, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4"},
    {"C12", 974, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4d5"},
    {"C12", 968, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4d5d8d5g5f6g7f6d1d2d5a5"},
    {"C12", 973, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4e5"},
    {"C12", 971, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4e5h7h6e5f6"},
    {"C12", 969, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4e5h7h6g5d2b4c3"},
    {"C12", 970, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4e5h7h6g5d2f6d7"},
    {"C12", 972, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4e5h7h6g5e3"},
    {"C12", 967, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8b4e4e5h7h6g5h4"},
    {"C13", 1007, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7"},
    {"C14", 1001, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7g5e7d8e7c3b5"},
    {"C14", 1003, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7g5e7d8e7d1d2"},
    {"C14", 1005, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7g5e7d8e7f1d3"},
    {"C14", 1004, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7g5e7d8e7f2f4"},
    {"C13", 951, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7h2h4"},
    {"C13", 953, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7h2h4a7a6"},
    {"C13", 952, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7h2h4c7c5"},
    {"C13", 954, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6d7h2h4e8g8"},
    {"C13", 1006, "e2e4e7e6d2d4d7d5b1c3g8f6c1g5f8e7e4e5f6e4"},
    {"C11", 1008, "e2e4e7e6d2d4d7d5b1c3g8f6e4d5"},
    {"C01", 1011, "e2e4e7e6d2d4d7d5b1c3g8f6e4d5e6d5c1g5"},
    {"C11", 1004, "e2e4e7e6d2d4d7d5b1c3g8f6e4e5"},
    {"C11", 977, "e2e4e7e6d2d4d7d5b1c3g8f6e4e5f6d7d1g4"},
    {"C11", 977, "e2e4e7e6d2d4d7d5b1c3g8f6e4e5f6d7f2f4c7c5d4c5b8c6"},
    {"C11", 977, "e2e4e7e6d2d4d7d5b1c3g8f6e4e5f6d7f2f4c7c5d4c5f8c5d1g4"},
    {"C11", 977, "e2e4e7e6d2d4d7d5b1c3g8f6e4e5f6d7f2f4c7c5g1f3"},
    {"C11", 978, "e2e4e7e6d2d4d7d5b1c3g8f6e4e5f6d7f2f4c7c5g1f3b8c6c1e3"},
    {"C11", 1000, "e2e4e7e6d2d4d7d5b1c3g8f6f1d3"},
    {"C03", 979, "e2e4e7e6d2d4d7d5b1d2"},
    {"C03", 979, "e2e4e7e6d2d4d7d5b1d2a7a6"},
    {"C03", 983, "e2e4e7e6d2d4d7d5b1d2b8c6"},
    {"C04", 983, "e2e4e7e6d2d4d7d5b1d2b8c6g1f3g8f6"},
    {"C07", 986, "e2e4e7e6d2d4d7d5b1d2c7c5"},
    {"C07", 986, "e2e4e7e6d2d4d7d5b1d2c7c5c2c3"},
    {"C07", 984, "e2e4e7e6d2d4d7d5b1d2c7c5e4d5d8d5"},
    {"C08", 986, "e2e4e7e6d2d4d7d5b1d2c7c5e4d5e6d5"},
    {"C07", 986, "e2e4e7e6d2d4d7d5b1d2c7c5e4d5g8f6"},
    {"C07", 986, "e2e4e7e6d2d4d7d5b1d2c7c5g1f3"},
    {"C10", 976, "e2e4e7e6d2d4d7d5b1d2d5e4d2e4b8d7g1f3g8f6e4f6d7f6c2c3"},
    {"C03", 979, "e2e4e7e6d2d4d7d5b1d2f7f5"},
    {"C03", 981, "e2e4e7e6d2d4d7d5b1d2f8e7"},
    {"C05", 982, "e2e4e7e6d2d4d7d5b1d2g8f6"},
    {"C05", 980, "e2e4e7e6d2d4d7d5b1d2g8f6e4e5f6d7f1d3c7c5c2c3b7b6"},
    {"C06", 985, "e2e4e7e6d2d4d7d5b1d2g8f6e4e5f6d7f1d3c7c5c2c3b8c6g1e2c5d4c3d4d7b6"},
    {"C00", 1010, "e2e4e7e6d2d4d7d5c1e3"},
    {"C00", 1010, "e2e4e7e6d2d4d7d5c2c4"},
    {"C00", 1010, "e2e4e7e6d2d4d7d5c2c4d5e4"},
    {"C00", 1010, "e2e4e7e6d2d4d7d5d1e2e6e5f2f4e5f4"},
    {"C01", 1011, "e2e4e7e6d2d4d7d5e4d5"},
    {"C01", 1011, "e2e4e7e6d2d4d7d5e4d5e6d5b1c3"},
    {"C01", 1012, "e2e4e7e6d2d4d7d5e4d5e6d5b1c3g8f6c1g5b8c6"},
    {"C01", 1011, "e2e4e7e6d2d4d7d5e4d5e6d5c2c4"},
    {"C01", 1011, "e2e4e7e6d2d4d7d5e4d5e6d5g1f3"},
    {"C02", 992, "e2e4e7e6d2d4d7d5e4e5"},
    {"C02", 992, "e2e4e7e6d2d4d7d5e4e5c7c5"},
    {"C02", 992, "e2e4e7e6d2d4d7d5e4e5c7c5b2b4"},
    {"C02", 992, "e2e4e7e6d2d4d7d5e4e5c7c5c2c3"},
    {"C02", 992, "e2e4e7e6d2d4d7d5e4e5c7c5c2c3b8c6"},
    {"C02", 994, "e2e4e7e6d2d4d7d5e4e5c7c5c2c3b8c6g1f3"},
    {"C02", 997, "e2e4e7e6d2d4d7d5e4e5c7c5c2c3b8c6g1f3d8b6a2a3"},
    {"C02", 996, "e2e4e7e6d2d4d7d5e4e5c7c5c2c3b8c6g1f3d8b6f1d3"},
    {"C02", 993, "e2e4e7e6d2d4d7d5e4e5c7c5d1g4"},
    {"C02", 995, "e2e4e7e6d2d4d7d5e4e5c7c5d4c5"},
    {"C02", 992, "e2e4e7e6d2d4d7d5e4e5c7c5g1f3"},
    {"C02", 992, "e2e4e7e6d2d4d7d5e4e5c8d7"},
    {"C00", 990, "e2e4e7e6d2d4d7d5f1d3"},
    {"C00", 1010, "e2e4e7e6d2d4d7d5g1f3"},
    {"C00", 1010, "e2e4e7e6d2d4d7d5g1f3d5e4f3e5"},
    {"C00", 999, "e2e4e7e6d2d4d7d5g1h3"},
    {"C00", 1010, "e2e4e7e6d2d4f7f5"},
    {"C00", 1010, "e2e4e7e6d2d4f7f5e4f5"},
    {"C00", 1010, "e2e4e7e6d2d4g8f6"},
    {"C00", 950, "e2e4e7e6e4e5"},
    {"C00", 950, "e2e4e7e6f1b5"},
    {"C00", 950, "e2e4e7e6f2f4"},
    {"C00", 950, "e2e4e7e6f2f4d7d5g1f3d5e4"},
    {"C00", 950, "e2e4e7e6g1f3"},
    {"C00", 991, "e2e4e7e6g1f3d7d5b1c3"},
    {"C00", 1014, "e2e4e7e6g1f3d7d5e4e5c7c5b2b4"},
    {"C00", 950, "e2e4e7e6g1f3f7f5"},
    {"C00", 950, "e2e4e7e6g2g3"},
    {"B00", 88, "e2e4f7f5"},
    {"B00", 263, "e2e4f7f6"},
    {"B00", 372, "e2e4f7f6d2d4b7b6c2c4c8b7"},
    {"B00", 232, "e2e4f7f6d2d4e8f7"},
    {"B00", 286, "e2e4g7g5"},
    {"B00", 286, "e2e4g7g5d2d4e7e5"},
    {"B00", 286, "e2e4g7g5d2d4f8g7"},
    {"B00", 286, "e2e4g7g5d2d4h7h6h2h4g5g4"},
    {"B06", 903, "e2e4g7g6"},
    {"B06", 238, "e2e4g7g6b1c3f8g7f2f4c7c5g1f3d8a5"},
    {"B06", 235, "e2e4g7g6d2d4d7d6b1c3c7c6"},
    {"B06", 903, "e2e4g7g6d2d4f7f5"},
    {"B06", 903, "e2e4g7g6d2d4f8g7"},
    {"B06", 903, "e2e4g7g6d2d4f8g7b1c3"},
    {"B06", 903, "e2e4g7g6d2d4f8g7b1c3b7b6"},
    {"B06", 903, "e2e4g7g6d2d4f8g7b1c3c7c5"},
    {"B06", 238, "e2e4g7g6d2d4f8g7b1c3c7c5c1e3"},
    {"B06", 238, "e2e4g7g6d2d4f8g7b1c3c7c5d4c5d8a5"},
    {"B06", 238, "e2e4g7g6d2d4f8g7b1c3c7c5d4c5g7c3b2c3d8a5"},
    {"B06", 238, "e2e4g7g6d2d4f8g7b1c3c7c5d4d5g7c3b2c3d8a5"},
    {"B06", 238, "e2e4g7g6d2d4f8g7b1c3c7c5g1f3d8a5f1c4"},
    {"B06", 238, "e2e4g7g6d2d4f8g7b1c3c7c5g1f3d8a5f1e2d7d6"},
    {"B06", 906, "e2e4g7g6d2d4f8g7b1c3c7c6g1f3d7d6"},
    {"B06", 903, "e2e4g7g6d2d4f8g7b1c3d7d5"},
    {"B06", 903, "e2e4g7g6d2d4f8g7b1c3d7d6"},
    {"B06", 903, "e2e4g7g6d2d4f8g7b1c3d7d6f2f4"},
    {"B06", 906, "e2e4g7g6d2d4f8g7b1c3d7d6g1f3"},
    {"B06", 903, "e2e4g7g6d2d4f8g7c1d2"},
    {"B06", 238, "e2e4g7g6d2d4f8g7c2c4c7c5b1c3d7d6c1e3d8a5"},
    {"B06", 238, "e2e4g7g6d2d4f8g7c2c4c7c5b1c3d7d6d4c5d8a5"},
    {"B06", 238, "e2e4g7g6d2d4f8g7c2c4c7c5d4d5d7d6b1c3d8a5"},
    {"B06", 905, "e2e4g7g6d2d4f8g7c2c4c7c5g1f3d7d6f1e2d8a5"},
    {"B06", 904, "e2e4g7g6d2d4f8g7f1c4"},
    {"B06", 904, "e2e4g7g6d2d4f8g7f1c4b7b5"},
    {"B06", 903, "e2e4g7g6d2d4f8g7f1d3"},
    {"B06", 903, "e2e4g7g6d2d4f8g7f2f4"},
    {"B06", 238, "e2e4g7g6d2d4f8g7f2f4c7c5c2c3d8a5"},
    {"B06", 238, "e2e4g7g6d2d4f8g7f2f4c7c5g1f3d8a5"},
    {"B06", 903, "e2e4g7g6d2d4f8g7g1f3b7b6"},
    {"B06", 238, "e2e4g7g6d2d4f8g7g1f3c7c5c1e3d8a5"},
    {"B07", 903, "e2e4g7g6d2d4f8g7g1f3d7d6c2c3"},
    {"B06", 239, "e2e4g7g6d2d4f8g7g2g3c7c5d4c5d8a5"},
    {"B06", 239, "e2e4g7g6d2d4f8g7g2g3c7c5g1f3d8a5"},
    {"B06", 903, "e2e4g7g6d2d4g8f6"},
    {"B06", 903, "e2e4g7g6d2d4g8f6e4e5f6h5f1e2d7d6"},
    {"B06", 904, "e2e4g7g6f1c4f8g7d1f3e7e6d2d4g7d4"},
    {"B06", 238, "e2e4g7g6g1f3f8g7d2d4c7c5f1c4c5d4f3d4d8a5"},
    {"B02", 240, "e2e4g8f6"},
    {"B02", 256, "e2e4g8f6b1c3d7d5"},
    {"B02", 256, "e2e4g8f6b1c3d7d5d2d3d5e4c1g5"},
    {"B02", 256, "e2e4g8f6b1c3d7d5e4d5c7c6"},
    {"B02", 256, "e2e4g8f6b1c3d7d5e4e5f6d7e5e6"},
    {"B02", 251, "e2e4g8f6d2d3"},
    {"B02", 253, "e2e4g8f6e4e5f6d5"},
    {"B02", 253, "e2e4g8f6e4e5f6d5b1a3"},
    {"B02", 253, "e2e4g8f6e4e5f6d5b1c3"},
    {"B02", 253, "e2e4g8f6e4e5f6d5b2b3"},
    {"B02", 241, "e2e4g8f6e4e5f6d5c2c4"},
    {"B02", 241, "e2e4g8f6e4e5f6d5c2c4d5b6a2a4"},
    {"B02", 241, "e2e4g8f6e4e5f6d5c2c4d5b6b2b3"},
    {"B02", 242, "e2e4g8f6e4e5f6d5c2c4d5b6c4c5"},
    {"B02", 252, "e2e4g8f6e4e5f6d5c2c4d5b6c4c5b6d5b1c3d5c3d2c3d7d6c1g5"},
    {"B02", 252, "e2e4g8f6e4e5f6d5c2c4d5b6c4c5b6d5f1c4e7e6b1c3"},
    {"B02", 243, "e2e4g8f6e4e5f6d5c2c4d5b6c4c5b6d5f1c4e7e6b1c3d7d6"},
    {"B02", 252, "e2e4g8f6e4e5f6d5c2c4d5b6c4c5b6d5f1c4e7e6b1c3d7d6c3d5e6d5c4d5"},
    {"B02", 241, "e2e4g8f6e4e5f6d5c2c4d5f4"},
    {"B03", 253, "e2e4g8f6e4e5f6d5d2d4"},
    {"B03", 253, "e2e4g8f6e4e5f6d5d2d4b7b5"},
    {"B03", 253, "e2e4g8f6e4e5f6d5d2d4d7d6"},
    {"B03", 253, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4"},
    {"B03", 252, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6c4c5"},
    {"B03", 254, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6e5d6"},
    {"B03", 255, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6e5d6c7d6b1c3g7g6h2h3f8g7g1f3e8g8f1e2b8c6e1g1c8f5c1f4"},
    {"B03", 244, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6f2f4"},
    {"B03", 247, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6f2f4d6e5f4e5b8c6c1e3"},
    {"B03", 245, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6f2f4d6e5f4e5b8c6c1e3c8f5b1c3e7e6g1f3d8d7f1e2e8c8e1g1f8e7"},
    {"B03", 248, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6f2f4d6e5f4e5b8c6g1f3c8g4e5e6f7e6c4c5"},
    {"B03", 246, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6f2f4g7g6"},
    {"B03", 257, "e2e4g8f6e4e5f6d5d2d4d7d6c2c4d5b6g1f3c8g4f1e2"},
    {"B03", 253, "e2e4g8f6e4e5f6d5d2d4d7d6f1c4"},
    {"B04", 257, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3"},
    {"B04", 257, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3b8c6"},
    {"B05", 262, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3c8g4"},
    {"B05", 258, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3c8g4c2c4"},
    {"B04", 257, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3d5b6"},
    {"B04", 261, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3d6e5"},
    {"B04", 259, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3g7g6"},
    {"B04", 260, "e2e4g8f6e4e5f6d5d2d4d7d6g1f3g7g6f1c4d5b6c4b3f8g7a2a4"},
    {"B02", 250, "e2e4g8f6e4e5f6d5f1c4d5b6c4b3c7c5d2d3"},
    {"B02", 240, "e2e4g8f6e4e5f6e4"},
    {"B02", 240, "e2e4g8f6e4e5f6e4d2d4e7e6"},
    {"B02", 240, "e2e4g8f6e4e5f6e4d2d4f7f6"},
    {"B02", 249, "e2e4g8f6e4e5f6g8"},
    {"B02", 249, "e2e4g8f6e4e5f6g8d2d4f7f5"},
    {"B02", 240, "e2e4g8f6f1c4"},
    {"B02", 240, "e2e4g8f6f1c4f6e4c4f7"},
    {"B00", 231, "e2e4g8h6"},
    {"B00", 231, "e2e4g8h6d2d4g7g6c2c4f7f6"},
    {"B00", 287, "e2e4h7h5"},
    {"B00", 287, "e2e4h7h5d2d4g8f6"},
    {"B00", 341, "e2e4h7h6"},
    {"B00", 341, "e2e4h7h6d2d4e7e5"},
    {"A00", 119, "f2f3"},
    {"A00", 119, "f2f3d7d5e2e4g7g6d2d4d5e4c2c3"},
    {"A00", 119, "f2f3e7e5e1f2"},
    {"C20", 119, "f2f3e7e5e2e4g8f6f1c4"},
    {"A00", 119, "f2f3e7e5g2g4d8h4"},
    {"A00", 119, "f2f3f7f5e2e4f5e4b1c3"},
    {"A02", 120, "f2f4"},
    {"A02", 120, "f2f4b7b5"},
    {"A03", 124, "f2f4d7d5"},
    {"A03", 124, "f2f4d7d5c2c4"},
    {"A03", 124, "f2f4d7d5e2e4"},
    {"A03", 124, "f2f4d7d5e2e4d5e4b1c3g8f6d1e2"},
    {"A03", 124, "f2f4d7d5e2e4d5e4b1c3g8f6g1e2"},
    {"A03", 121, "f2f4d7d5g1f3g8f6e2e3c7c5"},
    {"A03", 124, "f2f4d7d5g2g4"},
    {"A02", 122, "f2f4e7e5"},
    {"A02", 122, "f2f4e7e5b1c3"},
    {"A02", 122, "f2f4e7e5d2d4e5d4g1f3c7c5c2c3"},
    {"A02", 122, "f2f4e7e5f4e5b8c6"},
    {"A02", 123, "f2f4e7e5f4e5d7d6e5d6f8d6g1f3g7g5"},
    {"A02", 122, "f2f4e7e5f4e5d7d6e5d6g8f6"},
    {"A02", 122, "f2f4e7e5f4e5f7f6"},
    {"A02", 122, "f2f4e7e5f4e5g8e7"},
    {"A02", 120, "f2f4f7f5d2d4d7d5"},
    {"A02", 120, "f2f4f7f5e2e4"},
    {"A02", 120, "f2f4f7f5e2e4f5e4b1c3g8f6g2g4"},
    {"A02", 120, "f2f4g7g5"},
    {"A02", 120, "f2f4g8f6c2c4"},
    {"A02", 120, "f2f4g8f6g1f3g7g6b2b4"},
    {"A02", 120, "f2f4g8h6"},
    {"A02", 120, "f2f4h7h6g1f3g7g5"},
    {"A04", 178, "g1f3"},
    {"A04", 178, "g1f3a7a5"},
    {"A04", 178, "g1f3a7a6"},
    {"A04", 178, "g1f3b7b5"},
    {"A04", 178, "g1f3b7b6"},
    {"A04", 408, "g1f3b8a6e2e4c7c5"},
    {"A04", 178, "g1f3b8a6e2e4g8h6"},
    {"A04", 178, "g1f3b8c6"},
    {"A04", 178, "g1f3c7c5"},
    {"A04", 905, "g1f3c7c5c2c4g7g6d2d4f8g7e2e4d8a5"},
    {"A42", 238, "g1f3c7c5c2c4g7g6d2d4f8g7e2e4d8a5b1c3d7d6"},
    {"A04", 905, "g1f3c7c5c2c4g7g6d2d4f8g7e2e4d8b6"},
    {"A04", 178, "g1f3c7c5d2d4c5d4e2e3"},
    {"A04", 761, "g1f3c7c5e2e3g7g6d2d4f8g7d4c5d8a5"},
    {"A04", 178, "g1f3c7c6"},
    {"A06", 178, "g1f3d7d5"},
    {"A06", 178, "g1f3d7d5a2a4"},
    {"A06", 178, "g1f3d7d5b1c3"},
    {"A06", 137, "g1f3d7d5b2b3"},
    {"A06", 178, "g1f3d7d5b2b3c7c5c2c4d5c4b1c3"},
    {"A06", 137, "g1f3d7d5b2b3c7c5e2e4"},
    {"A06", 137, "g1f3d7d5b2b3g8f6c1b2c7c5e2e4"},
    {"A12", 162, "g1f3d7d5b2b3g8f6c1b2g7g6c2c4c7c6"},
    {"A09", 161, "g1f3d7d5c2c4"},
    {"A09", 161, "g1f3d7d5c2c4b7b5"},
    {"A12", 163, "g1f3d7d5c2c4c7c6b2b3"},
    {"A12", 163, "g1f3d7d5c2c4c7c6b2b3c8f5"},
    {"A12", 163, "g1f3d7d5c2c4c7c6b2b3c8f5c1b2"},
    {"A12", 163, "g1f3d7d5c2c4c7c6b2b3c8g4"},
    {"A14", 162, "g1f3d7d5c2c4c7c6g2g3g8f6f1g2e7e6b2b3f8e7c1b2"},
    {"A09", 167, "g1f3d7d5c2c4d5c4"},
    {"A09", 166, "g1f3d7d5c2c4d5c4e2e3c8e6"},
    {"A09", 165, "g1f3d7d5c2c4d5d4"},
    {"A09", 165, "g1f3d7d5c2c4d5d4b2b4c7c5"},
    {"A09", 165, "g1f3d7d5c2c4d5d4b2b4g7g5"},
    {"A09", 165, "g1f3d7d5c2c4d5d4e2e3c7c5b2b4"},
    {"A09", 165, "g1f3d7d5c2c4d5d4h1g1"},
    {"A14", 163, "g1f3d7d5c2c4e7e6g2g3g8f6f1g2f8e7e1g1e8g8b2b3c7c6c1b2"},
    {"A06", 178, "g1f3d7d5d2d3"},
    {"D02", 199, "g1f3d7d5d2d4c8g4"},
    {"D63", 630, "g1f3d7d5d2d4g8f6c2c4e7e6b1c3f8e7c1g5e8g8e2e3b8d7a1c1b7b6c4d5e6d5f1b5"},
    {"D64", 627, "g1f3d7d5d2d4g8f6c2c4e7e6b1c3f8e7c1g5e8g8e2e3b8d7a1c1c7c6d1c2f6e4"},
    {"A06", 178, "g1f3d7d5e2e3c7c5c2c4d5c4b2b3"},
    {"D45", 664, "g1f3d7d5e2e3g8f6c2c4c7c6b1c3e7e6b2b3f8d6c1b2e8g8d2d4b8d7"},
    {"E14", 543, "g1f3d7d5e2e3g8f6c2c4e7e6b1c3f8e7d2d4e8g8b2b3b7b6c4d5e6d5c1b2c8b7f1d3"},
    {"A07", 942, "g1f3d7d5g2g3"},
    {"A07", 946, "g1f3d7d5g2g3c7c5"},
    {"A08", 946, "g1f3d7d5g2g3c7c5f1g2"},
    {"A08", 947, "g1f3d7d5g2g3c7c5f1g2b8c6"},
    {"A08", 178, "g1f3d7d5g2g3c7c5f1g2b8c6d2d4"},
    {"A08", 178, "g1f3d7d5g2g3c7c5f1g2b8c6d2d4g8f6"},
    {"A07", 943, "g1f3d7d5g2g3c7c6f1g2c8g4e1g1b8d7"},
    {"D02", 213, "g1f3d7d5g2g3c7c6f1g2g8f6e1g1c8g4d2d4e7e6"},
    {"A07", 943, "g1f3d7d5g2g3c8g4"},
    {"A07", 943, "g1f3d7d5g2g3c8g4f1g2b8d7"},
    {"A07", 942, "g1f3d7d5g2g3e7e5"},
    {"A07", 942, "g1f3d7d5g2g3g7g6"},
    {"A14", 17, "g1f3d7d5g2g3g8f6f1g2e7e6e1g1f8e7c2c4e8g8b2b3c7c5"},
    {"A06", 178, "g1f3d7d5h1g1"},
    {"A04", 178, "g1f3d7d6"},
    {"A04", 178, "g1f3d7d6d2d4e7e5"},
    {"A04", 178, "g1f3d7d6e2e4c8g4"},
    {"A04", 178, "g1f3e7e5"},
    {"A04", 178, "g1f3e7e5f3e5b8c6e5c6d7c6"},
    {"A04", 178, "g1f3e7e6"},
    {"A04", 178, "g1f3e7e6c2c4a7a6b1c3c7c5g2g3b7b5"},
    {"A04", 181, "g1f3f7f5"},
    {"A04", 181, "g1f3f7f5d2d3g8f6e2e4"},
    {"A04", 179, "g1f3f7f5e2e4"},
    {"A04", 178, "g1f3f7f6"},
    {"A04", 178, "g1f3f7f6e2e4g8h6d2d4h6f7"},
    {"A04", 178, "g1f3g7g5"},
    {"A04", 178, "g1f3g7g6"},
    {"A04", 905, "g1f3g7g6d2d4f8g7e2e4d7d6c2c4c7c5d4c5d8a5"},
    {"A05", 178, "g1f3g8f6"},
    {"A05", 178, "g1f3g8f6a2a4g7g6b2b4"},
    {"A05", 178, "g1f3g8f6b1c3b8c6"},
    {"A05", 178, "g1f3g8f6b2b3"},
    {"A05", 171, "g1f3g8f6b2b4g7g6c1b2"},
    {"A12", 162, "g1f3g8f6c2c4c7c6b2b3d7d5c1b2c8f5"},
    {"A05", 178, "g1f3g8f6e2e3"},
    {"A05", 178, "g1f3g8f6e2e4"},
    {"A05", 945, "g1f3g8f6g2g3b7b5"},
    {"A05", 942, "g1f3g8f6g2g3d7d5"},
    {"A07", 942, "g1f3g8f6g2g3d7d5f1g2c7c6e1g1c8f5"},
    {"A11", 162, "g1f3g8f6g2g3d7d5f1g2c7c6e1g1c8f5d2d3h7h6c2c4e7e6"},
    {"A07", 948, "g1f3g8f6g2g3d7d5f1g2c7c6e1g1c8g4"},
    {"A07", 942, "g1f3g8f6g2g3d7d5f1g2e7e6"},
    {"A07", 942, "g1f3g8f6g2g3d7d5f1g2e7e6e1g1f8e7"},
    {"A05", 942, "g1f3g8f6g2g3g7g6"},
    {"A05", 178, "g1f3g8f6g2g3g7g6b2b3f8g7c1b2e8g8f1g2d7d6e1g1"},
    {"A05", 944, "g1f3g8f6g2g3g7g6b2b4"},
    {"A04", 408, "g1f3g8h6d2d4g7g6"},
    {"A04", 178, "g1f3h7h6"},
    {"A00", 117, "g1h3"},
    {"A00", 117, "g1h3d7d5g2g3e7e5f2f4"},
    {"A00", 53, "g2g3"},
    {"A00", 53, "g2g3c7c5"},
    {"A00", 53, "g2g3d7d5f1g2c7c5"},
    {"A00", 53, "g2g3d7d5f1g2c7c6"},
    {"A00", 53, "g2g3d7d5f1g2e7e5b2b4"},
    {"A00", 53, "g2g3d7d5f1g2e7e5c2c4d5c4b2b3"},
    {"A00", 53, "g2g3d7d5f1g2e7e6"},
    {"A07", 53, "g2g3d7d5g1f3g7g5"},
    {"A00", 53, "g2g3e7e5g1f3"},
    {"A00", 53, "g2g3e7e5g1f3e5e4f3g1g8f6b2b4"},
    {"A00", 53, "g2g3e7e5g1f3e5e4f3h4"},
    {"A00", 53, "g2g3f7f5"},
    {"A00", 53, "g2g3f7f5e2e4f5e4d1h5g7g6"},
    {"A00", 53, "g2g3g7g5"},
    {"A00", 54, "g2g3g7g6"},
    {"A00", 53, "g2g3g8f6"},
    {"A00", 53, "g2g3h7h5g1f3h5h4"},
    {"A00", 129, "g2g4"},
    {"A00", 129, "g2g4d7d5e2e4d5e4b1c3"},
    {"A00", 129, "g2g4d7d5e2e4d5e4b1c3e7e5d2d3"},
    {"A00", 129, "g2g4d7d5e2e4d5e4b1c3h7h5"},
    {"A00", 130, "g2g4d7d5f1g2"},
    {"A00", 131, "g2g4d7d5f1g2c7c6"},
    {"A00", 130, "g2g4d7d5f1g2c7c6c2c4d5c4b2b3"},
    {"A00", 131, "g2g4d7d5f1g2c7c6g4g5"},
    {"A00", 130, "g2g4d7d5f1g2c8g4c2c4"},
    {"A00", 130, "g2g4d7d5f1g2c8g4c2c4d5d4"},
    {"A00", 130, "g2g4d7d5f1g2e7e5d2d4e5d4c2c3"},
    {"A00", 130, "g2g4d7d5f1g2h7h5g4h5"},
    {"A00", 129, "g2g4d7d5h2h3e7e5f1g2c7c6"},
    {"A00", 129, "g2g4e7e5f1g2d7d5c2c4"},
    {"A00", 129, "g2g4e7e5h2h3b8c6"},
    {"A00", 129, "g2g4f7f5"},
    {"A00", 129, "g2g4g7g5"},
    {"A00", 129, "g2g4g7g5f2f4"},
    {"A00", 134, "h2h3"},
    {"A00", 134, "h2h3h7h5g2g4"},
    {"A00", 133, "h2h4"},
    {"A00", 133, "h2h4a7a5"},
    {"A00", 133, "h2h4c7c5b2b4"},
    {"A00", 133, "h2h4d7d5d2d4c7c5e2e4"},
    {"A00", 133, "h2h4d7d5d2d4c7c5g1f3c5d4c2c3"},
    {"A00", 133, "h2h4d7d5h1h3"},
    {"A00", 133, "h2h4e7e5d2d4e5d4c2c3"},
    {"A00", 133, "h2h4f7f5e2e4f5e4d2d3"},
    {"A00", 133, "h2h4g7g5"},
};
const int OPENINGS_COUNT = sizeof OPENINGS / sizeof OPENINGS[0];
