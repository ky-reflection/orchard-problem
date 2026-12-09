#pragma once

#include <array>
#include <utility>
#include <vector>

constexpr int prime = 1009;
constexpr int max_variables = 16;
using Row = std::array<int, max_variables>;
using Cell = std::pair<int, int>;

inline int mod(int value) {
    int remainder = value % prime;
    return remainder < 0 ? remainder + prime : remainder;
}

// The input equations and equality queries have Euclidean norm at most 2.
// For at most nine rows, 2^9 < prime, so Hadamard's bound ensures the
// computed rank and the zero/nonzero row-span tests agree with Q.
struct Equations {
    std::array<Row, max_variables> basis{};
    int variables;
    int rank = 0;
    int pivot_determinant = 1;

    void reduce(Row& row) const {
        for (int pivot = 0; pivot < variables; ++pivot) {
            int scale = row[pivot];
            if (scale == 0 || basis[pivot][pivot] == 0) {
                continue;
            }
            row[pivot] = 0;
            for (int column = pivot + 1; column < variables; ++column) {
                row[column] = mod(row[column] - scale * basis[pivot][column]);
            }
        }
    }

    void add(Row row) {
        reduce(row);
        for (int pivot = 0; pivot < variables; ++pivot) {
            if (row[pivot] == 0) {
                continue;
            }
            static const auto inverses = [] {
                std::array<int, prime> inverse{};
                inverse[1] = 1;
                for (int value = 2; value < prime; ++value) {
                    inverse[value] = mod(-(prime / value) * inverse[prime % value]);
                }
                return inverse;
            }();
            int leading = row[pivot];
            int scale = inverses[leading];
            for (int column = pivot; column < variables; ++column) {
                row[column] = mod(row[column] * scale);
            }
            basis[pivot] = row;
            pivot_determinant = mod(pivot_determinant * leading);
            ++rank;
            return;
        }
    }
};

inline std::vector<Cell> grid_cells(const std::vector<int>& cycles) {
    std::vector<Cell> cells;
    int start = 0;
    for (int cycle : cycles) {
        for (int i = 0; i < cycle; ++i) {
            cells.emplace_back(start + i, start + i);
            cells.emplace_back(start + i, start + (i + 1) % cycle);
        }
        start += cycle;
    }
    return cells;
}
