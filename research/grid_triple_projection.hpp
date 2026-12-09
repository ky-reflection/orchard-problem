#pragma once

#include "grid_linear.hpp"

#include <cmath>
#include <cstdlib>
#include <numeric>

constexpr int width = 7;
constexpr int finite = 2 * width;
using Integer = std::int64_t;
using Form = std::array<Integer, finite>;
using Forms = std::array<Form, finite>;
using Column = std::array<Integer, 4>;

inline Forms lift(const std::array<Row, max_variables>& rows, int determinant) {
    Forms exact{};
    for (int i = 0; i < finite; ++i) {
        for (int j = 0; j < finite; ++j) {
            int residue = mod(determinant * rows[i][j]);
            exact[i][j] = residue <= prime / 2 ? residue : residue - prime;
        }
    }
    return exact;
}

inline Form combine(const Form& a, Integer s, const Form& b, Integer t) {
    Form out{};
    for (int i = 0; i < finite; ++i) {
        out[i] = s * a[i] + t * b[i];
    }
    return out;
}

inline Integer determinant(const Column& a, const Column& b) {
    return a[0] * b[3] + a[3] * b[0] - a[1] * b[2] - a[2] * b[1];
}

enum class TripleStatus { impossible, possible, forced };

struct Projection {
    Forms coordinates;
    Forms diagonals;
    const std::array<int, max_variables>& mates;

    bool allowed_factor(Form factor) const {
        Integer divisor = 0;
        for (Integer value : factor) {
            divisor = std::gcd(divisor, value);
        }
        if (divisor == 0) {
            return true;
        }
        int first = 0;
        while (factor[first] == 0) {
            ++first;
        }
        for (Integer& value : factor) {
            value /= divisor;
        }
        auto defines_factor = [&](const Form& a, const Form& b) {
            Integer leading = a[first] - b[first];
            if (leading == 0 || leading % factor[first] != 0) {
                return false;
            }
            Integer multiple = leading / factor[first];
            for (int i = first + 1; i < finite; ++i) {
                if (a[i] - b[i] != multiple * factor[i]) {
                    return false;
                }
            }
            for (int i = 0; i < first; ++i) {
                if (a[i] != b[i]) {
                    return false;
                }
            }
            return true;
        };
        for (int i = 0; i < finite; ++i) {
            for (int j = i < width ? 0 : width; j < i; ++j) {
                if (defines_factor(coordinates[i], coordinates[j])) {
                    return false;
                }
            }
            for (int j = 0; j < i; ++j) {
                if (mates[i] != j && defines_factor(diagonals[i], diagonals[j])) {
                    return false;
                }
            }
        }
        return true;
    }

    TripleStatus binary(const std::array<Form, 4>& forms, const Column& a, const Column& b,
                  int row_a, int row_b) const {
        Integer aa = determinant(a, a) / 2;
        Integer ab = determinant(a, b);
        Integer bb = determinant(b, b) / 2;
        if (aa == 0 && ab == 0 && bb == 0) {
            return TripleStatus::forced;
        }
        // On the rank-two image, these forms recover the two parameters
        // of a*t+b*u up to one common nonzero scalar.
        Form t = combine(forms[row_a], b[row_b], forms[row_b], -b[row_a]);
        Form u = combine(forms[row_b], a[row_a], forms[row_a], -a[row_b]);
        if (aa == 0) {
            return allowed_factor(u) || (ab != 0 && allowed_factor(combine(t, ab, u, bb)))
                       ? TripleStatus::possible : TripleStatus::impossible;
        }
        Integer discriminant = ab * ab - 4 * aa * bb;
        if (discriminant < 0) {
            return TripleStatus::impossible;
        }
        Integer root = static_cast<Integer>(std::sqrt(static_cast<long double>(discriminant)));
        while ((root + 1) * (root + 1) <= discriminant) {
            ++root;
        }
        while (root * root > discriminant) {
            --root;
        }
        if (root * root != discriminant) {
            return TripleStatus::possible;
        }
        return allowed_factor(combine(t, 2 * aa, u, ab + root)) ||
                       allowed_factor(combine(t, 2 * aa, u, ab - root))
                   ? TripleStatus::possible : TripleStatus::impossible;
    }

    TripleStatus check(const std::array<Form, 4>& forms) const {
        std::array<Column, finite> columns{};
        for (int j = 0; j < finite; ++j) {
            for (int i = 0; i < 4; ++i) {
                columns[j][i] = forms[i][j];
            }
        }
        int j = 0;
        while (j < finite && columns[j] == Column{}) {
            ++j;
        }
        if (j == finite) {
            std::abort();
        }
        Column a = columns[j++];
        int row_a = 0;
        while (a[row_a] == 0) {
            ++row_a;
        }
        int row_b = 0;
        Column b{};
        Column minor{};
        for (; j < finite; ++j) {
            b = columns[j];
            for (int i = 0; i < 4; ++i) {
                minor[i] = a[row_a] * b[i] - a[i] * b[row_a];
            }
            if (minor != Column{}) {
                while (minor[row_b] == 0) {
                    ++row_b;
                }
                break;
            }
        }
        if (j == finite) {
            return determinant(a, a) == 0 ? TripleStatus::forced : TripleStatus::impossible;
        }
        auto cofactor = [](const Column& a, const Column& b, const Column& c, int omitted) {
            int i = (omitted + 1) % 4;
            int j = (omitted + 2) % 4;
            int k = (omitted + 3) % 4;
            Integer minor = a[i] * (b[j] * c[k] - b[k] * c[j])
                          - a[j] * (b[i] * c[k] - b[k] * c[i])
                          + a[k] * (b[i] * c[j] - b[j] * c[i]);
            return omitted % 2 == 0 ? minor : -minor;
        };
        for (++j; j < finite; ++j) {
            const Column& c = columns[j];
            Column normal{};
            for (int i = 0; i < 4; ++i) {
                normal[i] = cofactor(a, b, c, i);
            }
            if (normal == Column{}) {
                continue;
            }
            if (determinant(normal, normal) != 0) {
                return TripleStatus::possible;
            }
            for (int k = j + 1; k < finite; ++k) {
                if (std::inner_product(normal.begin(), normal.end(), columns[k].begin(), Integer{0}) != 0) {
                    return TripleStatus::possible;
                }
            }
            // Swapping the first chosen matrix position with the upper
            // left by row and column permutations preserves determinant zero.
            int lead = 0;
            while (normal[lead] == 0) {
                ++lead;
            }
            Form first = combine(forms[lead ^ 1], normal[lead], forms[lead ^ 3], normal[lead ^ 2]);
            Form second = combine(forms[lead ^ 2], normal[lead], forms[lead ^ 3], normal[lead ^ 1]);
            return allowed_factor(first) || allowed_factor(second)
                       ? TripleStatus::possible : TripleStatus::impossible;
        }
        return binary(forms, a, b, row_a, row_b);
    }
};

