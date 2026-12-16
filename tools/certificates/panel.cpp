// Auxiliary modular solver for large weighted power memberships.
// This program proposes multipliers. The resulting identities are checked
// over the prime field in Python and from the original equations in Lean.
//
// Build with  c++ -O3 -march=native -std=c++17 panel.cpp -lopenblas -o panel
// Input: the modulus, number of monomials, number of shifts, number of
// equations, target index, then monomial keys, equations and their shifts.
#include <algorithm>
#include <cblas.h>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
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
static_assert(W * 63 * 63 + 63 < (1 << 24));

template <int P> int inverse(int n) {
    for (int i = 1; i < P; ++i)
        if (n * i % P == 1)
            return i;
    throw std::runtime_error("singular pivot");
}

template <int P> void solve(int m, int n, std::vector<Row> &a) {
    const auto start = Clock::now();
    std::vector<int> pivots;
    std::vector<int> panel(m * W), inv(W);
    std::vector<float> transform(W * W), coeff(TILE * W);
    std::vector<float> upper(static_cast<size_t>(W) * (n + 1));
    std::vector<float> block(static_cast<size_t>(TILE) * (n + 1));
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
        const int width = n + 1 - stop;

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
        std::cerr << "columns " << stop << "/" << n << ", rank " << rank << "/" << m
                  << ", updated " << active.size() << ", elapsed "
                  << std::chrono::duration<double>(Clock::now() - start).count() << "s\n";
    }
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
    for (int v : x)
        std::cout << v << '\n';
}
} // namespace

int main() {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::cin.exceptions(std::ios_base::badbit | std::ios_base::failbit);
    int p, m, n, r, t;
    std::cin >> p >> m >> n >> r >> t;
    if (p != 37 && p != 43)
        throw std::runtime_error("unsupported prime");
    if (m <= 0 || n <= 0 || r <= 0 || t < 0 || t >= m || m > 130000 || n > 155000)
        throw std::runtime_error("unexpected matrix size");
    std::vector<Row> a(m);
    std::unordered_map<Key, int> idx;
    idx.reserve(m * 2);
    for (int i = 0; i < m; ++i) {
        Key x;
        std::cin >> x;
        idx.emplace(x, i);
        a[i] = std::make_unique<Byte[]>(n + 1);
    }
    a[t][n] = p - 1;
    std::vector<std::vector<std::pair<Key, int>>> equations(r);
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
    for (int j = 0; j < n; ++j) {
        int i;
        Key x;
        std::cin >> i >> x;
        for (const auto &[key, v] : equations.at(i))
            a[idx.at(key + x)][j] = v;
    }
    if (p == 37)
        solve<37>(m, n, a);
    else
        solve<43>(m, n, a);
}
