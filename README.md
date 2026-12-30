# Шахматный тренер

Игра в шахматы с ботом, который разбирает твои ходы: показывает ошибки, подсказывает лучший ход и считает точность. Написан на C++ и [raylib](https://www.raylib.com).

*A chess trainer in C++ and raylib: play a bot, get every move graded, and review your own PGN games. The interface is in Russian.*

![Шахматный тренер](screenshot.png)

## Возможности

- Оценка каждого хода: лучший, хороший, неточность, ошибка, зевок
- Точность хода и всей партии в процентах по формуле [Lichess](https://lichess.org/page/accuracy)
- Подсказка лучшего хода стрелкой
- Разбор готовых партий: вставь PGN или FEN из буфера обмена
- Названия дебютов на русском и коды ECO
- 4 уровня бота, игра за белых или черных, режим без бота
- Все правила: рокировка, взятие на проходе, превращение, мат, пат и ничьи

## Сборка

Нужны компилятор C++17 и raylib 5.0 или новее.

**Windows (MSYS2, терминал UCRT64)**

```sh
pacman -S mingw-w64-ucrt-x86_64-gcc mingw-w64-ucrt-x86_64-raylib
g++ chess_trainer.cpp -o chess_trainer.exe -lraylib -lopengl32 -lgdi32 -lwinmm
./chess_trainer.exe
```

В VS Code открой папку проекта и нажми `Ctrl+Shift+B`. Сборка рассчитана на MSYS2 в `C:\msys64`.

**Linux**

```sh
g++ chess_trainer.cpp -o chess_trainer -lraylib -lGL -lm -lpthread -ldl -lrt -lX11
./chess_trainer
```

## Управление

| Клавиша | Действие |
|---|---|
| Мышь | Ход: клик по фигуре и клетке или перетаскивание |
| `H` | Подсказка |
| `Z` | Вернуть ход или играть с выбранной позиции |
| `←` `→` `Home` `End` | Листать партию |
| `N` | Новая партия |
| `F` | Сменить цвет |
| `F1`-`F5` | Уровень бота, `F5` - без бота |
| `Ctrl+V` / `Ctrl+C` | Вставить / скопировать партию (PGN) |

## Свои фигуры

Положи рядом с программой папку `resources` с файлами `w_pawn.png`, `b_king.png` и так далее (`pawn`, `knight`, `bishop`, `rook`, `queen`, `king`).

## Ограничения

Бот слабее Stockfish, поэтому в сложных позициях оценки могут быть неточными.

## Лицензия

Код: [MIT](LICENSE). Дебюты взяты из базы [lichess-org/chess-openings](https://github.com/lichess-org/chess-openings) (CC0), названия переведены на русский.
