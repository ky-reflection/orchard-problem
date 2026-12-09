// Minimum number of ordinary swaps in a wiring segment with at most triple crossings.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>

enum class Result { exists, impossible, budget };

struct Segment {
    std::array<int, 14> wires{};
    int size = 0;
    int nodes = 0;
    int limit = 0;
    std::unordered_map<std::uint64_t, int> failed;

    int inversions() const {
        int total = 0;
        for (int i = 0; i < size; ++i) {
            for (int j = i + 1; j < size; ++j) {
                total += wires[i] > wires[j];
            }
        }
        return total;
    }

    int parity_bound() const {
        int changed = 0;
        for (int i = 0; i < size; ++i) {
            changed += (i ^ wires[i]) & 1;
        }
        return changed / 2;
    }

    std::uint64_t key() const {
        std::uint64_t state = 0;
        for (int i = 0; i < size; ++i) {
            state = (state << 4) | static_cast<unsigned>(wires[i]);
        }
        return state;
    }

    Result sort(int ordinary, int inversions) {
        if (ordinary < parity_bound() || ordinary > inversions) {
            return Result::impossible;
        }
        if (inversions == 0) {
            return Result::exists;
        }
        auto state = key();
        auto known = failed.find(state);
        // Each triple reversal can instead be made as three ordinary swaps.
        // All budgets for a state have the same residue modulo three.
        if (known != failed.end() && known->second >= ordinary) {
            return Result::impossible;
        }
        if (nodes == limit) {
            return Result::budget;
        }
        ++nodes;
        // A prefix containing exactly the smallest ranks has no inversions
        // with the other wires. Moves in the two blocks commute, so finish
        // the first unsorted block before trying moves to its right.
        int first = 0;
        while (wires[first] == first) {
            ++first;
        }
        int last = first;
        int maximum = wires[first];
        while (maximum > last) {
            maximum = std::max(maximum, wires[++last]);
        }
        for (int i = first; i + 2 <= last; ++i) {
            if (wires[i] > wires[i + 1] && wires[i + 1] > wires[i + 2]) {
                std::swap(wires[i], wires[i + 2]);
                Result result = sort(ordinary, inversions - 3);
                std::swap(wires[i], wires[i + 2]);
                if (result != Result::impossible) {
                    return result;
                }
            }
        }
        if (ordinary) {
            for (int i = first; i + 1 <= last; ++i) {
                if (wires[i] > wires[i + 1]) {
                    std::swap(wires[i], wires[i + 1]);
                    Result result = sort(ordinary - 1, inversions - 1);
                    std::swap(wires[i], wires[i + 1]);
                    if (result != Result::impossible) {
                        return result;
                    }
                }
            }
        }
        failed[state] = ordinary;
        return Result::impossible;
    }
};

int main() {
    int size, maximum, limit;
    std::cout << "status,bound,nodes" << std::endl;
    while (std::cin >> size >> maximum >> limit) {
        if (size < 1 || size > 14 || maximum < 0 || limit < 1) {
            return 2;
        }
        Segment segment{{}, size, 0, limit, {}};
        unsigned seen = 0;
        for (int i = 0; i < size; ++i) {
            if (!(std::cin >> segment.wires[i]) || segment.wires[i] < 0 || segment.wires[i] >= size) {
                return 2;
            }
            seen |= 1U << segment.wires[i];
        }
        if (seen != (1U << size) - 1) {
            return 2;
        }
        int crossings = segment.inversions();
        int steps = crossings % 3;
        while (steps < segment.parity_bound()) {
            steps += 3;
        }
        Result result = Result::impossible;
        for (; steps <= maximum; steps += 3) {
            result = segment.sort(steps, crossings);
            if (result != Result::impossible) {
                break;
            }
        }
        const char* status = result == Result::exists ? "exact"
                            : result == Result::budget ? "budget" : "above";
        std::cout << status << ',' << steps << ',' << segment.nodes << std::endl;
    }
}
