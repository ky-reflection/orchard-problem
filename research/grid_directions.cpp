#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

#include "grid_diagonals.hpp"

void run(const std::vector<int>& cycles, int singles) {
    DiagonalMatchings search{};
    search.width = std::accumulate(cycles.begin(), cycles.end(), 0);
    search.cells = grid_cells(cycles);
    Equations equations{};
    equations.variables = 2 * search.width;
    std::array<std::uint64_t, 9> feasible_by_rank{};
    auto accept = [&](const Equations& solved, const auto&, const auto&) {
        ++feasible_by_rank[solved.rank];
    };
    search.visit((1U << (2 * search.width)) - 1, singles, equations, accept);
    for (std::size_t i = 0; i < cycles.size(); ++i) {
        std::cout << (i == 0 ? "" : "+") << cycles[i];
    }
    std::cout << ',' << singles << ',' << search.tried;
    for (auto count : feasible_by_rank) {
        std::cout << ',' << count;
    }
    std::cout << std::endl;
}

void partitions(int remaining, int minimum, std::vector<int>& cycles) {
    if (remaining == 0) {
        run(cycles, 0);
        run(cycles, 2);
        return;
    }
    for (int part = minimum; part <= remaining; ++part) {
        cycles.push_back(part);
        partitions(remaining - part, part, cycles);
        cycles.pop_back();
    }
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: grid_directions width\n";
        return 2;
    }
    int width = std::stoi(argv[1]);
    if (width < 2 || width > max_variables / 2) {
        return 2;
    }
    std::cout << "cycle_partition,singles,tried,rank_0,rank_1,rank_2,rank_3,rank_4,rank_5,rank_6,rank_7,rank_8\n";
    std::vector<int> cycles;
    partitions(width, 2, cycles);
}
