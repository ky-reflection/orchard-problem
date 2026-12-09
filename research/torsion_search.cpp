#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint64_t;

struct TripleSystem {
    int size;
    int initial_count = 0;
    std::vector<std::vector<Mask>> pairs_through;

    TripleSystem(int modulus, int second_factor, int residue)
        : size(modulus * second_factor), pairs_through(size) {
        for (int a = 0; a < size; ++a) {
            for (int b = a + 1; b < size; ++b) {
                int x = (residue - a % modulus - b % modulus) % modulus;
                int y = (-(a / modulus) - (b / modulus)) % second_factor;
                int c = (x + modulus) % modulus + modulus * ((y + second_factor) % second_factor);
                if (c <= b) {
                    continue;
                }
                ++initial_count;
                pairs_through[a].push_back((Mask{1} << b) | (Mask{1} << c));
                pairs_through[b].push_back((Mask{1} << a) | (Mask{1} << c));
                pairs_through[c].push_back((Mask{1} << a) | (Mask{1} << b));
            }
        }
    }
};

struct Search {
    const TripleSystem& system;
    int best;
    Mask witness = 0;
    std::uint64_t nodes = 0;

    void visit(Mask points, Mask eligible, int deletions, int count) {
        ++nodes;
        if (count <= best || std::popcount(eligible) < deletions) {
            return;
        }
        if (deletions == 0) {
            best = count;
            witness = points;
            return;
        }

        std::vector<std::pair<int, int>> candidates;
        for (Mask remaining = eligible; remaining != 0; remaining &= remaining - 1) {
            int point = std::countr_zero(remaining);
            int degree = 0;
            for (Mask pair : system.pairs_through[point]) {
                degree += (points & pair) == pair;
            }
            candidates.emplace_back(degree, point);
        }

        // The sum counts a lost triple once per deleted vertex. Each pair of
        // deletions can account for at most one extra count.
        std::sort(candidates.begin(), candidates.end());
        if (deletions == 1) {
            auto [degree, point] = candidates.front();
            if (count - degree > best) {
                best = count - degree;
                witness = points ^ (Mask{1} << point);
            }
            return;
        }
        int lower_loss = -deletions * (deletions - 1) / 2;
        for (int i = 0; i < deletions; ++i) {
            lower_loss += candidates[i].first;
        }
        if (count - lower_loss <= best) {
            return;
        }

        // Every deletion set has exactly one increasing order. Try deletions
        // with smaller immediate loss first to find strong witnesses early.
        for (auto [degree, point] : candidates) {
            Mask bit = Mask{1} << point;
            visit(points ^ bit, eligible & ~((bit << 1) - 1), deletions - 1, count - degree);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "Usage: torsion_search first_n last_n max_group_order\n";
        return 2;
    }
    int first = std::stoi(argv[1]);
    int last = std::stoi(argv[2]);
    int limit = std::stoi(argv[3]);
    if (first < 3 || first > last || last > limit || limit > 62) {
        std::cerr << "Require 3 <= first_n <= last_n <= max_group_order <= 62\n";
        return 2;
    }

    std::cout << "n,modulus,second_factor,target,maximum,witness_mask,nodes\n";
    for (int order = first; order <= limit; ++order) {
        for (int second : {1, 2}) {
            // When the first factor is odd the product is cyclic.
            if (second == 2 && order % 4 != 0) {
                continue;
            }
            int modulus = order / second;
            // Reduce targets modulo 3G and use negation to identify residues 1 and 2.
            int targets = modulus % 3 == 0 ? 2 : 1;
            for (int target = 0; target < targets; ++target) {
                TripleSystem system(modulus, second, target);
                Mask all = (Mask{1} << order) - 1;
                for (int n = first; n <= std::min(last, order); ++n) {
                    Search search{system, -1};
                    search.visit(all, all, order - n, system.initial_count);
                    std::cout << n << ',' << modulus << ',' << second << ',' << target << ','
                              << search.best << ',' << search.witness << ',' << search.nodes << '\n';
                }
            }
        }
    }
}
