// Polynomial left kernels by pointwise interpolation over F_1789.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using S = uint16_t;
using Row = vector<S>;
using Mat = vector<Row>;
constexpr int P = 1789;
int n, m, h;
S inv[P];
inline int neg(int x) { return x ? P - x : 0; }
void scale(S *a, int n, int x) {
  for (int i = 0; i < n; i++)
    a[i] = (a[i] * x) % P;
}
void addmul(S *__restrict__ a, const S *__restrict__ b, int n, int x) {
  for (int i = 0; i < n; i++)
    a[i] = (a[i] + b[i] * x) % P;
}
int dot(const S *a, const S *b, int n) {
  unsigned v = 0;
  for (int i = 0; i < n; i++)
    v += unsigned(a[i]) * b[i];
  return v % P;
}
struct Entry {
  int j;
  Row a;
};
vector<vector<Entry>> E;
vector<int> d;
void read_mat() {
  int p;
  cin >> n >> m >> p;
  assert(P == p && n < 800);
  d.assign(n, 0);
  E.resize(n);
  for (int i = 0; i < n; i++) {
    int k;
    cin >> k;
    for (int u = 0; u < k; u++) {
      Entry e;
      int l;
      cin >> e.j >> l;
      e.a.resize(l);
      for (S &x : e.a)
        cin >> x;
      d[i] = max(d[i], l - 1);
      E[i].push_back(move(e));
    }
  }
  h = *max_element(d.begin(), d.end()) + 2;
  for (int i = 1; i < P; i++)
    for (int j = 1; j < P; j++)
      if (i * j % P == 1)
        inv[i] = j;
}
Row powers(int t, int len) {
  Row a(len);
  a[0] = 1;
  for (int i = 1; i < len; i++)
    a[i] = a[i - 1] * t % P;
  return a;
}
// Eliminate the nonconstant columns, carrying the row operations.
Mat kernel(int t) {
  auto v = powers(t, h);
  Mat M(n, Row(m + n));
  int k = 0;
  for (int i = 0; i < n; i++) {
    M[i][m + i] = 1;
    for (auto &e : E[i])
      if (e.j)
        M[i][e.j] = dot(e.a.data(), v.data(), e.a.size());
  }
  for (int j = 1; j < m; j++) {
    int u = k;
    while (u < n && !M[u][j])
      u++;
    if (u == n)
      continue;
    swap(M[k], M[u]);
    scale(&M[k][j], m + n - j, inv[M[k][j]]);
    for (int i = k + 1; i < n; i++)
      if (M[i][j])
        addmul(&M[i][j], &M[k][j], m + n - j, neg(M[i][j]));
    k++;
  }
  Mat H;
  for (int i = k; i < n; i++)
    H.emplace_back(M[i].begin() + m, M[i].end());
  return H;
}
struct Step {
  int t;
  Mat H;
  vector<int> piv, other;
};
vector<Step> hist;
Step transform(int t, const Mat &C, const Mat &K, int height) {
  auto v = powers(t, height);
  Mat B(n, Row(n));
  Mat A(K.size(), Row(n));
  for (int i = 0; i < n; i++) {
    vector<unsigned> tmp(n, 0);
    for (int j = 0; j < height; j++) {
      auto x = &C[i][j * n];
      auto y = v[j];
      for (int l = 0; l < n; l++)
        tmp[l] += unsigned(y) * x[l];
    }
    for (int j = 0; j < n; j++)
      B[i][j] = tmp[j] % P;
    for (int l = 0; l < (int)K.size(); l++)
      A[l][i] = dot(K[l].data(), B[i].data(), n);
  }
  vector<int> order(n);
  iota(order.begin(), order.end(), 0);
  stable_sort(order.begin(), order.end(),
              [](int i, int j) { return d[i] > d[j]; });
  vector<int> piv, other;
  int k = 0, r = K.size();
  for (int j : order) {
    int u = k;
    while (u < r && !A[u][j])
      u++;
    if (u == r) {
      other.push_back(j);
      continue;
    }
    swap(A[k], A[u]);
    piv.push_back(j);
    scale(A[k].data(), n, inv[A[k][j]]);
    for (int i = 0; i < r; i++)
      if (i != k && A[i][j])
        addmul(A[i].data(), A[k].data(), n, neg(A[i][j]));
    k++;
  }
  assert(k == r);
  return {t, move(A), move(piv), move(other)};
}
void step_dual(S *__restrict__ y, const S *__restrict__ x, int l, int t) {
  for (int i = 0; i < l; i++)
    y[i] = (y[i] + (P - t) * x[i]) % P;
}
void dual(Mat &C, Step const &s, int &height) {
  int r = s.piv.size();
  // Every pivot reduces the shifted degree by one. Inverse transpose
  // times the nodal polynomial has small degree throughout.
  const int tile = 128;
  for (int left = 0; left < height * n; left += tile) {
    int width = min(tile, height * n - left);
    for (int j : s.other) {
      if (d[j] < 0)
        abort();
      unsigned v[tile];
      S *y = &C[j][left];
      for (int u = 0; u < width; u++)
        v[u] = y[u];
      for (int k = 0; k < r; k++)
        if (s.H[k][j]) {
          int a = P - s.H[k][j];
          const S *x = &C[s.piv[k]][left];
          for (int u = 0; u < width; u++)
            v[u] += unsigned(a) * x[u];
        }
      for (int u = 0; u < width; u++)
        y[u] = v[u] % P;
    }
  }
  int nh = height;
  for (int i = 0; i < r; i++) {
    auto j = s.piv[i];
    if (d[j] < 0) {
      for (int v : s.other)
        assert(s.H[i][v] == 0);
      continue;
    }
    int hh = min(height, h - 1 - d[j]);
    assert(hh < h);
    S *a = C[j].data();
    for (int k = hh; k >= 1; k--) {
      for (int v = 0; v < n; v++)
        a[k * n + v] = (a[(k - 1) * n + v] + (P - s.t) * a[k * n + v]) % P;
    }
    scale(a, n, P - s.t);
    d[j]--;
    nh = max(nh, hh + 1);
  }
  height = nh;
}
// Apply the saved transition matrices in reverse order to recover a row.
void extract(int k, int nn, ostream &out) {
  Mat B(n, Row(nn + 2));
  B[k][0] = 1;
  int z = 1;
  for (int a = nn; a > 0; a--) {
    auto &s = hist[a - 1];
    int r = s.piv.size();
    for (int j : s.other) {
      auto &v = B[j];
      v[z] = v[z - 1];
      for (int i = z - 1; i > 0; i--)
        v[i] = (v[i - 1] + (P - s.t) * v[i]) % P;
      v[0] = v[0] * (P - s.t) % P;
      for (int u = 0; u < r; u++)
        if (s.H[u][j])
          addmul(v.data(), B[s.piv[u]].data(), z, s.H[u][j]);
    }
    z++;
  }
  out << nn << " " << n << " " << k << "\n";
  for (auto &b : B) {
    while (b.size() > 1 && !b.back())
      b.pop_back();
    for (auto v : b)
      out << v << " ";
    out << "\n";
  }
  out.flush();
}
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  read_mat();
  int maxN = argc > 1 ? atoi(argv[1]) : P - 8;
  int want = argc > 2 ? atoi(argv[2]) : 3;
  Mat C(n, Row(n * h));
  for (int j = 0; j < n; j++)
    C[j][j] = 1;
  int height = 1, r0 = -1;
  Row base(n);
  int test = P - 3;
  auto hpow = powers(test, h);
  for (int j = 0; j < n; j++)
    for (auto &e : E[j])
      if (e.j == 0)
        base[j] = dot(e.a.data(), hpow.data(), e.a.size());
  int count = 0;
  for (int t = 2; t < P - 3 && int(hist.size()) < maxN; t++) {
    if ((1 + t * t) % P == 0)
      continue;
    auto K = kernel(t);
    if (r0 < 0)
      r0 = K.size();
    if ((int)K.size() != r0) {
      cerr << "skip " << t << " dim " << K.size() << endl;
      continue;
    }
    auto s = transform(t, C, K, height);
    Row prev = base;
    for (int k = 0; k < r0; k++)
      base[s.piv[k]] = dot(s.H[k].data(), prev.data(), n);
    for (int j : s.other)
      base[j] = prev[j] * (test - t) % P;
    vector<int> frozen;
    for (int j : s.piv)
      if (!d[j])
        frozen.push_back(j);
    dual(C, s, height);
    hist.push_back(move(s));
    for (int j : frozen)
      if (base[j]) {
        cerr << "solution at " << hist.size() << " row " << j << " time "
             << double(clock()) / CLOCKS_PER_SEC << endl;
        extract(j, hist.size(), cout);
        if (++count == want)
          return 0;
      }
    if (t <= 3 || t % 100 == 0 || !frozen.empty()) {
      int num = 0;
      for (int i : d)
        if (i < 0)
          num++;
      cerr << "t=" << t << " null=" << r0 << " frozen=" << num
           << " h=" << height << " hi=" << *max_element(d.begin(), d.end())
           << " sec=" << double(clock()) / CLOCKS_PER_SEC << endl;
    }
  }
}
