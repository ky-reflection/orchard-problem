#pragma once

#include "grid_linear.hpp"

#include <bit>
#include <cstdint>

struct DiagonalMatchings {
    int width;
    std::vector<Cell> cells;
    std::array<int, max_variables> mates{};
    std::uint64_t tried = 0;

    Row difference(int cell) const {
        const auto [x, y] = cells[cell];
        Row row{};
        row[x] = 1;
        row[width + y] = prime - 1;
        return row;
    }

    template <typename Accept>
    void check(const Equations& equations, Accept& accept) {
        ++tried;
        std::array<Row, max_variables> coordinates{};
        for (int i = 0; i < 2 * width; ++i) {
            coordinates[i][i] = 1;
            equations.reduce(coordinates[i]);
            int axis_start = i < width ? 0 : width;
            for (int j = axis_start; j < i; ++j) {
                if (coordinates[i] == coordinates[j]) {
                    return;
                }
            }
        }

        std::array<Row, max_variables> differences{};
        for (int i = 0; i < 2 * width; ++i) {
            differences[i] = difference(i);
            equations.reduce(differences[i]);
            for (int j = 0; j < i; ++j) {
                if ((differences[i] == differences[j]) != (mates[i] == j)) {
                    return;
                }
            }
        }
        accept(equations, coordinates, differences);
    }

    template <typename Accept>
    void visit(unsigned available, int singles, const Equations& equations, Accept& accept) {
        if (available == 0) {
            check(equations, accept);
            return;
        }
        int a = std::countr_zero(available);
        available ^= 1U << a;
        if (singles > 0) {
            mates[a] = -1;
            visit(available, singles - 1, equations, accept);
        }
        if (std::popcount(available) < singles + 1) {
            return;
        }
        for (unsigned partners = available; partners != 0; partners &= partners - 1) {
            int b = std::countr_zero(partners);
            if (cells[a].first == cells[b].first || cells[a].second == cells[b].second) {
                continue;
            }
            Row row = difference(a);
            Row other = difference(b);
            for (int i = 0; i < 2 * width; ++i) {
                row[i] = mod(row[i] - other[i]);
            }
            Equations next = equations;
            next.add(row);
            mates[a] = b;
            mates[b] = a;
            visit(available ^ (1U << b), singles, next, accept);
        }
    }
};
