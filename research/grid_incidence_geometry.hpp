#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>

constexpr int vertices = 17;
using Mask = unsigned;
constexpr Mask full = (1U << vertices) - 1;
using Triple = std::array<int, 3>;

struct Incidences {
    // Zero means unknown. Store third points with an offset of one.
    std::array<std::array<int, vertices>, vertices> third{};
    std::array<Triple, 45> triples{};
    std::array<Mask, 45> masks{};
    std::array<Mask, vertices> ordinary{};
    int count = 0;

    void mark_ordinary(int a, int b) {
        if (third[a][b]) {
            std::abort();
        }
        ordinary[a] |= 1U << b;
        ordinary[b] |= 1U << a;
    }

    bool add(int a, int b, int c) {
        if (third[a][b] == c + 1 && third[b][c] == a + 1 && third[c][a] == b + 1) {
            return true;
        }
        if (third[a][b] || third[b][c] || third[c][a]
            || (ordinary[a] & (1U << b)) || (ordinary[b] & (1U << c)) || (ordinary[c] & (1U << a))) {
            return false;
        }
        if (count == static_cast<int>(triples.size()) || a == b || a == c || b == c) {
            std::abort();
        }
        third[a][b] = third[b][a] = c + 1;
        third[b][c] = third[c][b] = a + 1;
        third[c][a] = third[a][c] = b + 1;
        triples[count] = {a, b, c};
        masks[count++] = (1U << a) | (1U << b) | (1U << c);
        return true;
    }

    int crossing(int a, int b, int c, int d) const {
        int point = third[a][b];
        return point > 0 && point == third[c][d] ? point - 1 : -1;
    }

    bool pappus() {
        int previous;
        do {
            previous = count;
            for (int j = 0; j < count; ++j) {
                for (int i = 0; i < j; ++i) {
                    if (masks[i] & masks[j]) {
                        continue;
                    }
                    auto [a, b, c] = triples[i];
                    auto opposite = triples[j];
                    std::sort(opposite.begin(), opposite.end());
                    do {
                        auto [x, y, z] = opposite;
                        int ab = crossing(a, y, b, x);
                        int ac = crossing(a, z, c, x);
                        if (ab < 0 || ac < 0 || ab == ac) {
                            continue;
                        }
                        int bc = crossing(b, z, c, y);
                        if (bc < 0 || bc == ab || bc == ac) {
                            continue;
                        }
                        Mask conclusion = (1U << ab) | (1U << ac) | (1U << bc);
                        if ((conclusion & (masks[i] | masks[j])) == 0 && !add(ab, ac, bc)) {
                            return false;
                        }
                    } while (std::next_permutation(opposite.begin(), opposite.end()));
                }
            }
        } while (count != previous);
        return true;
    }

    bool desargues() {
        for (int center = 0; center < vertices; ++center) {
            std::array<std::array<int, 2>, (vertices - 1) / 2> rays{};
            int size = 0;
            for (int a = 0; a < vertices; ++a) {
                int b = third[center][a] - 1;
                if (a < b) {
                    rays[size++] = {a, b};
                }
            }
            for (int i = 0; i < size; ++i) {
                for (int j = 0; j < i; ++j) {
                    for (int k = 0; k < j; ++k) {
                        for (int flip = 0; flip < 4; ++flip) {
                            auto [a, x] = rays[i];
                            auto [b, y] = rays[j];
                            auto [c, z] = rays[k];
                            if (flip & 1) {
                                std::swap(b, y);
                            }
                            if (flip & 2) {
                                std::swap(c, z);
                            }
                            if (third[a][b] == c + 1 || third[x][y] == z + 1) {
                                continue;
                            }
                            int ab = crossing(a, b, x, y);
                            int ac = crossing(a, c, x, z);
                            int bc = crossing(b, c, y, z);
                            if (ab < 0 || ac < 0 || bc < 0 || ab == ac || ab == bc || ac == bc) {
                                continue;
                            }
                            Mask triangles = (1U << a) | (1U << b) | (1U << c) | (1U << x)
                                           | (1U << y) | (1U << z) | (1U << center);
                            Mask conclusion = (1U << ab) | (1U << ac) | (1U << bc);
                            if ((conclusion & triangles) == 0 && !add(ab, ac, bc)) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        return true;
    }
};

