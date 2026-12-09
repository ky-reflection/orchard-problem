#pragma once

#include <array>
#include <bit>
#include <cstdint>
#include <functional>

using Order = std::array<int, 20>;
using Mask = unsigned;
using Inversions = std::array<Mask, Order{}.size()>;
enum class Verdict { impossible, possible, budget };

inline int reverse_paired_groups(int rank, int size) {
    return size - 2 - (rank & ~1) + (rank & 1);
}

inline bool match(const Inversions& inversions, Mask left, Mask right) {
    if (!left) {
        return !right;
    }
    int a = std::countr_zero(left);
    Mask options = inversions[a] & right;
    for (Mask remaining = left & (left - 1); remaining; remaining &= remaining - 1) {
        int b = std::countr_zero(remaining);
        Mask candidate = inversions[b] & right;
        if (std::popcount(candidate) < std::popcount(options)) {
            a = b;
            options = candidate;
        }
    }
    for (; options; options &= options - 1) {
        Mask b = options & -options;
        if (match(inversions, left ^ (1U << a), right ^ b)) {
            return true;
        }
    }
    return false;
}

inline bool match_with_extra_wire(const Inversions& inversions, Mask neighbors,
                                  Mask even, Mask odd, int more_even, int more_odd) {
    if (!more_even && !more_odd) return match(inversions, even, odd);
    const bool choose_even = more_even != 0;
    Mask choices = neighbors & (choose_even ? even : odd);
    if (std::popcount(choices) < (choose_even ? more_even : more_odd)) return false;
    for (; choices; choices &= choices - 1) {
        const Mask chosen = choices & -choices;
        if (match_with_extra_wire(inversions, neighbors & ~chosen, even & ~chosen, odd & ~chosen,
                                  more_even - choose_even, more_odd - !choose_even)) return true;
    }
    return false;
}

struct InversionGraph {
    Inversions edges{};
    Mask needs = 0;

    InversionGraph(const Order& order, int size) {
        Order position{};
        for (int i = 0; i < size; ++i) {
            position[order[i]] = i;
        }
        Inversions lower{};
        for (int a = 1; a < size; ++a) {
            lower[a] = lower[a - 1] | (1U << position[a - 1]);
        }
        for (int a = 0; a < size; ++a) {
            const Mask before = (1U << a) - 1;
            edges[a] = before ^ lower[order[a]];
            needs |= static_cast<Mask>((a ^ order[a]) & 1) << a;
        }
    }

    bool ordinary_matching(int size) const {
        Mask used = 0;
        for (int a = 0; a < size; ++a) {
            Mask remaining = edges[a] & ~((1U << (a + 1)) - 1);
            for (; remaining; remaining &= remaining - 1) {
                int b = std::countr_zero(remaining);
                if (edges[a] & edges[b]) {
                    continue;
                }
                const Mask pair = (1U << a) | (1U << b);
                if ((pair & needs) != pair || (pair & used) || !((a ^ b) & 1)) {
                    return false;
                }
                used |= pair;
            }
        }
        Mask left = (needs & ~used) & 0x55555U;
        Mask right = (needs & ~used) & 0xAAAAAU;
        return std::popcount(left) == std::popcount(right) && match(edges, left, right);
    }

    bool one_extra_matching(int size) const {
        constexpr Mask even_positions = 0x55555U, odd_positions = 0xAAAAAU;
        Inversions forced{};
        Mask choices = (1U << size) - 1;
        for (int a = 0; a < size; ++a) {
            Mask remaining = edges[a] & ~((1U << (a + 1)) - 1);
            for (; remaining; remaining &= remaining - 1) {
                const int b = std::countr_zero(remaining);
                if (edges[a] & edges[b]) continue;
                forced[a] |= 1U << b;
                forced[b] |= 1U << a;
                if (!((a ^ b) & 1)) choices &= (1U << a) | (1U << b);
            }
        }
        Mask used = 0;
        for (int a = 0; a < size; ++a) {
            if (forced[a]) used |= 1U << a;
            if (std::popcount(forced[a]) > static_cast<int>((needs >> a) & 1)) choices &= 1U << a;
        }
        for (; choices; choices &= choices - 1) {
            const int extra = std::countr_zero(choices);
            const Mask wire = 1U << extra;
            // Only this wire can take two more swaps than its initial mismatch.
            // Its swap parities alternate, so a third swap needs a neighbor
            // of opposite initial parity to the wire.
            const int more_even = 1 + bool(wire & needs & odd_positions) -
                                  std::popcount(forced[extra] & even_positions);
            const int more_odd = 1 + bool(wire & needs & even_positions) -
                                 std::popcount(forced[extra] & odd_positions);
            if (more_even < 0 || more_odd < 0) continue;
            const Mask free = needs & ~(used | wire);
            const Mask even = free & even_positions, odd = free & odd_positions;
            if (std::popcount(even) - more_even != std::popcount(odd) - more_odd) continue;
            if (match_with_extra_wire(edges, edges[extra], even, odd, more_even, more_odd)) return true;
        }
        return false;
    }

    int ordinary_residue(int size) const {
        return (inversion_count(size) - std::popcount(needs) / 2) % 3;
    }

    int inversion_count(int size) const {
        int inversions = 0;
        for (int i = 0; i < size; ++i) {
            inversions += std::popcount(edges[i]);
        }
        return inversions / 2;
    }

    Order forced_degrees(int size) const {
        Order forced{};
        for (int a = 0; a < size; ++a) {
            Mask remaining = edges[a] & ~((1U << (a + 1)) - 1);
            for (; remaining; remaining &= remaining - 1) {
                int b = std::countr_zero(remaining);
                if (!(edges[a] & edges[b])) {
                    ++forced[a];
                    ++forced[b];
                }
            }
        }
        return forced;
    }

    int forced_excess(int size) const {
        const auto forced = forced_degrees(size);
        int bound = 0;
        for (int a = 0; a < size; ++a) {
            const int mismatch = (needs >> a) & 1;
            bound += (forced[a] + 1 - mismatch) / 2;
        }
        return bound;
    }

    bool allows_excess(int size, int excess) const {
        if (!excess) return ordinary_matching(size);
        if (excess == 1) return one_extra_matching(size);
        return forced_excess(size) <= excess;
    }
};

struct Key {
    std::uint64_t low, high;
    bool operator==(const Key&) const = default;
};

struct KeyHash {
    std::size_t operator()(const Key& key) const {
        return std::hash<std::uint64_t>{}(key.low ^ (key.high * 0x9e3779b97f4a7c15ULL));
    }
};

