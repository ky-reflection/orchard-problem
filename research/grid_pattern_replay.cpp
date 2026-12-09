#include "grid_wiring_order.hpp"

#include <algorithm>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using Pattern = std::vector<unsigned>;
using Patterns = std::vector<Pattern>;

enum class Limit { states, patterns };

class SectorPatterns {
public:
    SectorPatterns(int width, int max_states, std::size_t max_patterns)
        : width(width), max_states(max_states), max_patterns(max_patterns) {}

    const Patterns& run(Order order, int ordinary) {
        const InversionGraph graph(order, width);
        const int excess = ordinary - std::popcount(graph.needs) / 2;
        const int remaining = graph.inversion_count(width) - ordinary;
        if (excess < 0 || remaining < 0 || remaining % 3) return impossible;
        if (excess == 0 && !graph.ordinary_matching(width)) return impossible;
        if (excess > 0 && graph.forced_excess(width) > excess) return impossible;
        return enumerate(order, excess, ordinary, remaining / 3);
    }

    int visited() const { return states; }

private:
    int width, max_states, states = 0;
    std::size_t max_patterns;
    const Patterns impossible{}, finished{Pattern{}};
    std::unordered_map<Key, Patterns, KeyHash> possible;
    std::unordered_set<Key, KeyHash> absent;

    Key make_key(const Order& order, int excess) const {
        Key key{0, static_cast<std::uint64_t>(excess)};
        for (int i = 0; i < std::min(12, width); ++i) {
            key.low = (key.low << 5) | static_cast<unsigned>(order[i]);
        }
        for (int i = 12; i < width; ++i) {
            key.high = (key.high << 5) | static_cast<unsigned>(order[i]);
        }
        return key;
    }

    void add(std::set<Pattern>& results, const Patterns& suffixes, unsigned crossing = 0) const {
        for (const auto& suffix : suffixes) {
            if (crossing == 0) {
                results.insert(suffix);
            } else {
                auto pattern = suffix;
                pattern.insert(std::lower_bound(pattern.begin(), pattern.end(), crossing), crossing);
                results.insert(std::move(pattern));
            }
            if (results.size() > max_patterns) throw Limit::patterns;
        }
    }

    const Patterns& enumerate(Order& order, int excess, int ordinary, int triples) {
        int first = 0;
        while (first < width && order[first] == first) ++first;
        if (first == width) return excess == 0 ? finished : impossible;

        const Key key = make_key(order, excess);
        if (const auto found = possible.find(key); found != possible.end()) return found->second;
        if (absent.contains(key)) return impossible;
        if (states == max_states) throw Limit::states;
        ++states;

        int last = first, largest = order[first];
        while (last < largest) largest = std::max(largest, order[++last]);
        std::set<Pattern> results;
        for (int i = first; i < last; ++i) {
            const int a = order[i], b = order[i + 1];
            if (a < b) continue;
            if (ordinary > 0) {
                const int cost = 2 - ((i ^ a) & 1) - (((i + 1) ^ b) & 1);
                if (cost <= excess) {
                    std::swap(order[i], order[i + 1]);
                    const auto& suffixes = enumerate(order, excess - cost, ordinary - 1, triples);
                    std::swap(order[i], order[i + 1]);
                    add(results, suffixes);
                }
            }
            if (triples > 0 && i + 2 <= last && b > order[i + 2]) {
                const unsigned crossing = (static_cast<unsigned>(order[i + 2]) << 10) |
                                          (static_cast<unsigned>(b) << 5) | static_cast<unsigned>(a);
                std::swap(order[i], order[i + 2]);
                const auto& suffixes = enumerate(order, excess, ordinary, triples - 1);
                std::swap(order[i], order[i + 2]);
                add(results, suffixes, crossing);
            }
        }
        if (results.empty()) {
            absent.insert(key);
            return impossible;
        }
        return possible.emplace(key, Patterns(results.begin(), results.end())).first->second;
    }
};

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const int width = std::stoi(argv[1]), ordinary = std::stoi(argv[2]);
    const int max_states = std::stoi(argv[3]), max_patterns = std::stoi(argv[4]);
    if (width < 2 || width > 18 || ordinary < 0 || max_states < 1 || max_patterns < 1) return 2;
    Order order{};
    Mask labels = 0;
    for (int i = 0; i < width; ++i) {
        if (!(std::cin >> order[i]) || order[i] < 0 || order[i] >= width || (labels & (1U << order[i]))) {
            return 2;
        }
        labels |= 1U << order[i];
    }
    SectorPatterns sector(width, max_states, static_cast<std::size_t>(max_patterns));
    try {
        const auto& patterns = sector.run(order, ordinary);
        std::cout << "{\"status\":\"complete\",\"visited\":" << sector.visited() << ",\"patterns\":[";
        bool first_pattern = true;
        for (const auto& pattern : patterns) {
            if (!first_pattern) std::cout << ',';
            first_pattern = false;
            std::cout << '[';
            bool first_triple = true;
            for (unsigned crossing : pattern) {
                if (!first_triple) std::cout << ',';
                first_triple = false;
                std::cout << '[' << (crossing >> 10) << ',' << ((crossing >> 5) & 31U)
                          << ',' << (crossing & 31U) << ']';
            }
            std::cout << ']';
        }
        std::cout << "]}\n";
    } catch (Limit limit) {
        std::cout << "{\"status\":\"budget\",\"visited\":" << sector.visited()
                  << ",\"bound\":\"" << (limit == Limit::states ? "states" : "patterns") << "\"}\n";
    }
}
