// Auxiliary modular solver for large weighted power memberships.
// This program proposes multipliers. The resulting identities are checked
// over the prime field in Python and from the original equations in Lean.
//
// Build with  c++ -O3 -march=native -std=c++17 panel.cpp -lopenblas -o panel
// Input: the modulus, number of monomials, number of shifts, number of
// equations, target index, then monomial keys, equations and their shifts.
// The optional --layers flag enables weighted elimination for the 5:7 angle.
#include <algorithm>
#include <cblas.h>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using Byte = uint8_t;
using Key = uint64_t;
using Row = std::unique_ptr<Byte[]>;
using Clock = std::chrono::steady_clock;

// Every dot product uses positive integer representatives. No rounding
// occurs in binary32: a full panel contributes strictly less than 2^24.
constexpr int W = 768;
constexpr int TILE = 1536;
static_assert(W * 72 * 72 + 72 < (1 << 24));

template <int P> int inverse(int n) {
    for (int i = 1; i < P; ++i)
        if (n * i % P == 1)
            return i;
    throw std::runtime_error("singular pivot");
}

// Reduce the first n columns while applying the same operations to all RHS.
template <int P> std::vector<int> reduce(int m, int n, std::vector<Row> &a,
                                         int rhs = 1, bool log = true) {
    const auto start = Clock::now();
    std::vector<int> pivots;
    std::vector<int> panel(m * W), inv(W);
    std::vector<float> transform(W * W), coeff(TILE * W);
    std::vector<float> upper(static_cast<size_t>(W) * (n + rhs));
    std::vector<float> block(static_cast<size_t>(TILE) * (n + rhs));
    int rank = 0;
    for (int col = 0; col < n && rank < m; col += W) {
        const int stop = std::min(n, col + W);
        const int w = stop - col;
        const int first = rank;
        for (int i = rank; i < m; ++i)
            for (int j = 0; j < w; ++j)
                panel[i * W + j] = a[i][col + j];

        // Retain the eliminators below each pivot. All reductions outside
        // this panel are deferred, including normalization of pivot rows.
        for (int j = 0; j < w && rank < m; ++j) {
            int best = rank;
            while (best < m && panel[best * W + j] % P == 0)
                ++best;
            if (best == m)
                continue;
            if (best != rank) {
                std::swap(a[rank], a[best]);
                std::swap_ranges(&panel[rank * W], &panel[rank * W] + w, &panel[best * W]);
            }
            int *top = &panel[rank * W];
            const int d = inverse<P>(top[j] % P);
            inv[rank - first] = d;
            pivots.push_back(col + j);
            for (int t = j; t < w; ++t) {
                top[t] = top[t] * d % P;
                a[rank][col + t] = static_cast<Byte>(top[t]);
            }
            for (int i = rank + 1; i < m; ++i) {
                int *v = &panel[i * W];
                const int f = (P - v[j] % P) % P;
                v[j] = f;
                if (!f)
                    continue;
                for (int t = j + 1; t < w; ++t)
                    v[t] += f * top[t];
            }
            ++rank;
        }
        const int k = rank - first;
        if (!k)
            continue;
        const int width = n + rhs - stop;

        // Build the lower triangular change of basis on pivot rows.
        std::vector<int> tri(k * k);
        for (int i = 0; i < k; ++i) {
            int *row = &tri[i * k];
            row[i] = 1;
            for (int j = 0; j < i; ++j) {
                int c = panel[(first + i) * W + pivots[first + j] - col];
                for (int b = 0; b <= j; ++b)
                    row[b] += c * tri[j * k + b];
            }
            for (int j = 0; j < k; ++j) {
                row[j] = row[j] * inv[i] % P;
                transform[i * k + j] = static_cast<float>(row[j]);
            }
            auto *src = a[first + i].get() + stop;
            auto *dst = block.data() + static_cast<size_t>(i) * width;
            for (int j = 0; j < width; ++j)
                dst[j] = src[j];
        }
        cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, k, width, k, 1, transform.data(),
                    k, block.data(), width, 0, upper.data(), width);
        for (int i = 0; i < k; ++i) {
            auto *src = upper.data() + static_cast<size_t>(i) * width;
            auto *dst = a[first + i].get() + stop;
            for (int j = 0; j < width; ++j) {
                dst[j] = static_cast<int>(src[j]) % P;
                src[j] = dst[j];
            }
        }

        // Trailing update with only one tile in expanded representation.
        std::vector<int> active;
        for (int i = rank; i < m; ++i) {
            const int *row = &panel[i * W];
            for (int j = 0; j < k; ++j) {
                if (row[pivots[first + j] - col]) {
                    active.push_back(i);
                    break;
                }
            }
        }
        for (int lo = 0; lo < static_cast<int>(active.size()); lo += TILE) {
            const int len = std::min(TILE, static_cast<int>(active.size()) - lo);
            for (int u = 0; u < len; ++u) {
                const int i = active[lo + u];
                for (int j = 0; j < k; ++j)
                    coeff[u * k + j] = panel[i * W + pivots[first + j] - col];
                auto *src = a[i].get() + stop;
                auto *dst = block.data() + static_cast<size_t>(u) * width;
                for (int j = 0; j < width; ++j)
                    dst[j] = src[j];
            }
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, len, width, k, 1, coeff.data(),
                        k, upper.data(), width, 1, block.data(), width);
            for (int u = 0; u < len; ++u) {
                auto *src = block.data() + static_cast<size_t>(u) * width;
                auto *dst = a[active[lo + u]].get() + stop;
                for (int j = 0; j < width; ++j)
                    dst[j] = static_cast<int>(src[j]) % P;
            }
        }
        if (log)
            std::cerr << "columns " << stop << "/" << n << ", rank " << rank << "/" << m
                  << ", updated " << active.size() << ", elapsed "
                  << std::chrono::duration<double>(Clock::now() - start).count() << "s\n";
    }
    return pivots;
}

template <int P> std::vector<int> solve(int m, int n, std::vector<Row> &a) {
    const auto pivots = reduce<P>(m, n, a);
    const int rank = pivots.size();
    for (int i = rank; i < m; ++i)
        if (a[i][n])
            throw std::runtime_error("target outside span");
    std::vector<int> x(n);
    for (int i = rank - 1; i >= 0; --i) {
        const int j = pivots[i];
        int sum = 0;
        for (int s = j + 1; s < n; ++s)
            sum += a[i][s] * x[s];
        x[j] = (a[i][n] + P - sum % P) % P;
    }
    return x;
}

using Equations = std::vector<std::vector<std::pair<Key, int>>>;
using Shifts = std::vector<std::pair<int, Key>>;
using Index = std::unordered_map<Key, int>;

// Keys for the degree-seven input use six base-64 digits.
int weight(Key x) {
    int w = 0;
    for (int j = 2; j <= 7; ++j, x >>= 6)
        w += j * (x & 63);
    return w;
}

// Descend by weight. For each shifted last equation, retain its remainder
// and all the original multipliers. The resulting small residual system
// chooses a linear combination. Any nonzero residual makes the search fail.
template <int P> std::vector<int> layers(const Equations &eq, const Shifts &sh,
                                        const std::vector<Key> &keys, const Index &idx, int t) {
    const int m = keys.size(), n = sh.size(), last = eq.size() - 1;
    const auto start = Clock::now();
    const int base = std::find_if(sh.begin(), sh.end(),
        [last](auto &s) { return s.first == last; }) - sh.begin();
    const int rhs = n - base + 1;
    const int top = weight(keys.back());
    if (rhs > 2000 || top > 100)
        throw std::runtime_error("unexpected number of targets or layers");
    std::vector<int> begin(top + 2, m);
    std::vector<std::vector<int>> cols(top + 1);
    for (int i = 0; i < m; ++i) {
        int w = weight(keys[i]);
        if (w > top || (i && w < weight(keys[i-1])))
            throw std::runtime_error("bad row order");
        begin[w] = std::min(begin[w], i);
    }
    for (int w = top; w >= 0; --w)
        begin[w] = std::min(begin[w], begin[w + 1]);
    std::vector<int> rem(static_cast<size_t>(m) * rhs);
    std::vector<Row> saved(base), residual;
    rem[t * rhs + rhs - 1] = P - 1;
    for (int j = 0; j < n; ++j) {
        auto [i,x] = sh[j];
        if (j < base) {
            int w = 0;
            for (auto [u,v] : eq.at(i))
                w = std::max(w, weight(u));
            cols.at(w + weight(x)).push_back(j);
        } else {
            if (i != last)
                throw std::runtime_error("bad column order");
            for (auto [u,v] : eq.at(i))
                rem[idx.at(u+x) * rhs + j-base] = v;
        }
    }
    for (int w = top; w >= 0; --w) {
        const int r = begin[w+1] - begin[w], c = cols[w].size();
        std::vector<Row> a(r);
        for (int i = 0; i < r; ++i) {
            a[i] = std::make_unique<Byte[]>(c + rhs);
            auto src = rem.data() + (begin[w] + i) * rhs;
            for (int l = 0; l < rhs; ++l)
                a[i][c+l] = src[l] % P;
        }
        for (int j = 0; j < c; ++j) {
            auto [i,x] = sh[cols[w][j]];
            for (auto [u,v] : eq[i]) {
                int row = idx.at(u+x) - begin[w];
                if (row >= 0)
                    a.at(row)[j] = v;
            }
        }
        const auto piv = reduce<P>(r, c, a, rhs, false);
        const int rank = piv.size();
        for (int i = rank; i < r; ++i) {
            auto line = std::make_unique<Byte[]>(rhs);
            std::copy_n(a[i].get() + c, rhs, line.get());
            residual.push_back(std::move(line));
        }
        // Back substitution with every residual column at once.
        std::vector<int> v(rhs);
        for (int i = rank - 1; i >= 0; --i) {
            std::copy_n(a[i].get() + c, rhs, v.data());
            for (int k = i+1; k < rank; ++k) {
                const int f = a[i][piv[k]];
                if (!f)
                    continue;
                const auto x = saved[cols[w][piv[k]]].get();
                for (int l = 0; l < rhs; ++l)
                    v[l] += (P-f)*x[l];
            }
            int j = cols[w][piv[i]];
            auto x = std::make_unique<Byte[]>(rhs);
            for (int l = 0; l < rhs; ++l)
                x[l] = v[l] % P;
            auto [e,b] = sh[j];
            for (auto [u,d] : eq[e]) {
                int row = idx.at(b+u);
                if (row >= begin[w])
                    continue;
                int *dst = rem.data() + row * rhs;
                for (int l = 0; l < rhs; ++l)
                    dst[l] += (P-d)*x[l];
            }
            saved[j] = std::move(x);
        }
        std::cerr << "weight " << w << ", rank " << rank << "/" << r
                  << ", residual " << residual.size() << ", elapsed "
                  << std::chrono::duration<double>(Clock::now() - start).count() << "s\n";
    }
    std::vector<int> x = solve<P>(residual.size(), rhs-1, residual);
    x.insert(x.begin(), base, 0);
    for (int j = 0; j < base; ++j) {
        if (!saved[j])
            continue;
        int v = saved[j][rhs-1];
        for (int l = 0; l < rhs-1; ++l)
            v += (P-x[base+l])*saved[j][l];
        x[j] = v % P;
    }
    return x;
}
} // namespace

int main(int argc, char **argv) try {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::cin.exceptions(std::ios_base::badbit | std::ios_base::failbit);
    bool layered = argc == 2 && std::string(argv[1]) == "--layers";
    int p, m, n, r, t;
    std::cin >> p >> m >> n >> r >> t;
    if (p != 37 && p != 43 && p != 73)
        throw std::runtime_error("unsupported prime");
    if (m <= 0 || n <= 0 || r <= 0 || t < 0 || t >= m ||
        (layered ? (m > 500000 || n > 1000000 || p != 73) : (m > 130000 || n > 155000)))
        throw std::runtime_error("unexpected matrix size");
    Index idx;
    idx.reserve(m * 2);
    std::vector<Key> keys(m);
    for (int i = 0; i < m; ++i) {
        std::cin >> keys[i];
        idx.emplace(keys[i], i);
    }
    Equations equations(r);
    for (auto &f : equations) {
        int count;
        std::cin >> count;
        f.resize(count);
        for (auto &[key, v] : f) {
            std::cin >> key >> v;
            if (v < 0 || v >= p)
                throw std::runtime_error("invalid residue");
        }
    }
    Shifts shifts(n);
    for (auto &[i,x] : shifts)
        std::cin >> i >> x;
    std::vector<int> solution;
    if (layered) {
        solution = layers<73>(equations, shifts, keys, idx, t);
    } else {
        std::vector<Row> a(m);
        for (auto &row : a)
            row = std::make_unique<Byte[]>(n + 1);
        a[t][n] = p - 1;
        for (int j = 0; j < n; ++j) {
            auto [i,x] = shifts[j];
            for (auto [key,v] : equations.at(i))
                a[idx.at(key + x)][j] = v;
        }
        if (p == 37)
            solution = solve<37>(m, n, a);
        else if (p == 43)
            solution = solve<43>(m, n, a);
        else
            solution = solve<73>(m, n, a);
    }
    for (int v : solution)
        std::cout << v << '\n';
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
