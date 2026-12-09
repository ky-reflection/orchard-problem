// Exact compatibility of the six nonaxis directions through a saturated point.
#include "grid_linear.hpp"

#include <bit>
#include <cstdlib>
#include <iostream>

constexpr int width = 7;
constexpr int variables = 2 * width;
constexpr unsigned sign_rhs = 1U << variables;

struct Signs {
    std::array<unsigned, variables> basis{};

    bool add(unsigned equation) {
        while (equation & (sign_rhs - 1)) {
            int pivot = std::countr_zero(equation);
            if (basis[pivot] == 0) {
                basis[pivot] = equation;
                return true;
            }
            equation ^= basis[pivot];
        }
        return equation == 0;
    }
};

struct Search {
    const std::vector<Cell>& cells;
    std::array<int, 11> nonaxis{};
    std::array<Row, 11> slopes{};
    std::array<unsigned, 11> slope_signs{};
    std::array<int, 11> mates{};
    int x_origin;
    int y_origin;
    int tried = 0;
    int feasible = 0;
    std::array<int, 7> rank_count{};

    Search(const std::vector<Cell>& cells, int pivot)
        : cells(cells), x_origin(cells[pivot].first), y_origin(cells[pivot].second) {
        int count = 0;
        for (int i = 0; i < static_cast<int>(cells.size()); ++i) {
            auto [x, y] = cells[i];
            if (x != x_origin && y != y_origin) {
                nonaxis[count] = i;
                slopes[count][x] = prime - 1;
                slopes[count][width + y] = 1;
                slope_signs[count] = (1U << x) | (1U << (width + y));
                ++count;
            }
        }
        if (count != static_cast<int>(nonaxis.size())) {
            std::abort();
        }
    }

    void check(const Equations& logs, Signs signs) {
        ++tried;
        for (int offset : {0, width}) {
            int origin = offset == 0 ? x_origin : y_origin;
            for (int a = 0; a < width; ++a) {
                for (int b = a + 1; b < width; ++b) {
                    if (a == origin || b == origin) {
                        continue;
                    }
                    Row difference{};
                    difference[offset + a] = 1;
                    difference[offset + b] = prime - 1;
                    logs.reduce(difference);
                    if (difference == Row{} &&
                        !signs.add((1U << (offset + a)) | (1U << (offset + b)) | sign_rhs)) {
                        return;
                    }
                }
            }
        }
        auto reduced = slopes;
        for (auto& slope : reduced) {
            logs.reduce(slope);
        }
        for (int a = 0; a < 11; ++a) {
            for (int b = a + 1; b < 11; ++b) {
                if (b != mates[a] && reduced[a] == reduced[b] &&
                    !signs.add(slope_signs[a] ^ slope_signs[b] ^ sign_rhs)) {
                    return;
                }
            }
        }
        ++feasible;
        ++rank_count[logs.rank];
    }

    void visit(unsigned unpaired, const Equations& logs, const Signs& signs) {
        if (unpaired == 0) {
            check(logs, signs);
            return;
        }
        int a = std::countr_zero(unpaired);
        unpaired ^= 1U << a;
        for (unsigned choices = unpaired; choices != 0; choices &= choices - 1) {
            int b = std::countr_zero(choices);
            auto [ax, ay] = cells[nonaxis[a]];
            auto [bx, by] = cells[nonaxis[b]];
            if (ax == bx || ay == by) {
                continue;
            }
            mates[a] = b;
            mates[b] = a;
            Row difference{};
            for (int variable = 0; variable < variables; ++variable) {
                difference[variable] = mod(slopes[a][variable] - slopes[b][variable]);
            }
            auto next_logs = logs;
            next_logs.add(difference);
            auto next_signs = signs;
            if (!next_signs.add(slope_signs[a] ^ slope_signs[b])) {
                std::abort();
            }
            visit(unpaired ^ (1U << b), next_logs, next_signs);
        }
    }

    void run() {
        for (int diagonal = 0; diagonal < 11; ++diagonal) {
            Equations logs{{}, variables};
            logs.add(slopes[diagonal]);
            Signs signs;
            signs.add(slope_signs[diagonal]);
            mates[diagonal] = -1;
            visit(((1U << 11) - 1) ^ (1U << diagonal), logs, signs);
        }
    }
};

int main() {
    const std::vector<std::vector<int>> types{{7}, {2, 5}, {3, 4}, {2, 2, 3}};
    std::cout << "cycles,pivot_cycle,tried,feasible,rank_0,rank_1,rank_2,rank_3,rank_4,rank_5,rank_6\n";
    for (const auto& cycles : types) {
        auto cells = grid_cells(cycles);
        int start = 0;
        int previous = 0;
        for (int cycle : cycles) {
            if (cycle != previous) {
                Search search(cells, 2 * start);
                search.run();
                for (std::size_t i = 0; i < cycles.size(); ++i) {
                    if (i != 0) {
                        std::cout << '+';
                    }
                    std::cout << cycles[i];
                }
                std::cout << ',' << cycle << ',' << search.tried << ',' << search.feasible;
                for (int count : search.rank_count) {
                    std::cout << ',' << count;
                }
                std::cout << '\n';
            }
            previous = cycle;
            start += cycle;
        }
    }
}
