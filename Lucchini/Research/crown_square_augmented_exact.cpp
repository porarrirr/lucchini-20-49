#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
using U = uint64_t;

static int fm(int a, int b) {
    int r = 0;
    while (b) {
        if (b & 1) r ^= a;
        b >>= 1;
        a <<= 1;
        if (a & 4) a ^= 7;
    }
    return r;
}

using Mat = array<int, 4>;
static Mat mm(Mat x, Mat y) {
    return {
        fm(x[0], y[0]) ^ fm(x[1], y[2]),
        fm(x[0], y[1]) ^ fm(x[1], y[3]),
        fm(x[2], y[0]) ^ fm(x[3], y[2]),
        fm(x[2], y[1]) ^ fm(x[3], y[3])
    };
}

static const int N = 15360, D = 3, E = N * D;
static vector<Mat> H;
static map<Mat, int> hi;
static int hm[60][60], act[60][256], iv[60];
static inline int mul(int x, int y) {
    return (hm[x >> 8][y >> 8] << 8) | ((x & 255) ^ act[x >> 8][y & 255]);
}
static inline int inv(int x) {
    int h = iv[x >> 8];
    return h * 256 + act[h][x & 255];
}
static int ord(int g) {
    int x = g, k = 1;
    while (x) { x = mul(x, g); ++k; }
    return k;
}
static bool good(int x) {
    return !(x >> 8) && (fm(x & 3, (x >> 6) & 3) ^ fm((x >> 2) & 3, (x >> 4) & 3));
}

static vector<int> gen;
static void init_Q() {
    H.clear(); hi.clear(); gen.clear();
    Mat I = {1, 0, 0, 1};
    H.push_back(I);
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            for (int c = 0; c < 4; ++c)
                for (int d = 0; d < 4; ++d) {
                    Mat x = {a, b, c, d};
                    if (x != I && (fm(a, d) ^ fm(b, c)) == 1) H.push_back(x);
                }
    assert(H.size() == 60);
    for (int h = 0; h < 60; ++h) hi[H[h]] = h;
    for (int h = 0; h < 60; ++h) {
        for (int k = 0; k < 60; ++k) {
            hm[h][k] = hi[mm(H[h], H[k])];
            if (!hm[h][k]) iv[h] = k;
        }
        for (int w = 0; w < 256; ++w) {
            auto [a, b, c, d] = H[h];
            int x = w & 3, y = (w >> 2) & 3, z = (w >> 4) & 3, t = (w >> 6) & 3;
            act[h][w] = (fm(a, x) ^ fm(b, y))
                      | ((fm(c, x) ^ fm(d, y)) << 2)
                      | ((fm(a, z) ^ fm(b, t)) << 4)
                      | ((fm(c, z) ^ fm(d, t)) << 6);
        }
    }
    for (int a = 1; a < 60 && gen.empty(); ++a)
        if (ord(a * 256) == 3)
            for (int b = 1; b < 60 && gen.empty(); ++b)
                if (ord(b * 256) == 5) {
                    vector<int> q{0};
                    bool seen[60] = {true};
                    for (size_t i = 0; i < q.size(); ++i)
                        for (int g : {a, b}) {
                            int x = hm[q[i]][g];
                            if (!seen[x]) seen[x] = true, q.push_back(x);
                        }
                    if (q.size() == 60) gen = {a * 256, b * 256, 65};
                }
    assert(gen.size() == 3);
}

static vector<int> es(E), et(E), coord(E, -1), rev;

static vector<int> conjReps(int order, bool wantgood) {
    vector<bool> seen(N);
    vector<int> out;
    for (int q = 1; q < N; ++q) {
        if (!seen[q] && ord(q) == order && good(q) == wantgood) {
            out.push_back(q);
            vector<int> todo{q};
            seen[q] = true;
            for (size_t i = 0; i < todo.size(); ++i)
                for (int g : gen) {
                    int y = mul(mul(g, todo[i]), inv(g));
                    if (!seen[y]) seen[y] = true, todo.push_back(y);
                }
        }
    }
    return out;
}

using Bits = vector<U>;
static inline void xv(Bits &a, const Bits &b) {
    const size_t n = b.size();
    U * __restrict pa = a.data();
    const U * __restrict pb = b.data();
    for (size_t i = 0; i < n; ++i) pa[i] ^= pb[i];
}
static inline bool bit(const Bits &a, int i) { return (a[i >> 6] >> (i & 63)) & 1ULL; }
static inline void flip(Bits &a, int i) { a[i >> 6] ^= 1ULL << (i & 63); }
static vector<int> supp(const Bits &a) {
    vector<int> s;
    for (int i = 0; i < (int)a.size(); ++i)
        for (U w = a[i]; w; w &= w - 1) s.push_back(i * 64 + __builtin_ctzll(w));
    return s;
}
static bool zero(const Bits &a) {
    for (U w : a) if (w) return false;
    return true;
}

struct Gauss {
    int n, words, rank = 0;
    vector<Bits> piv;
    Gauss(int n = 0) : n(n), words((n + 63) / 64), piv(n) {}
    bool add(Bits r) {
        for (int k = words - 1; k >= 0; --k) {
            while (r[k]) {
                int h = 63 - __builtin_clzll(r[k]);
                int p = 64 * k + h;
                if (piv[p].empty()) {
                    r.resize(k + 1);
                    piv[p] = move(r);
                    ++rank;
                    return true;
                }
                const auto &a = piv[p];
                U * __restrict pr = r.data();
                const U * __restrict pa = a.data();
                for (int j = 0; j <= k; ++j) pr[j] ^= pa[j];
            }
        }
        return false;
    }
    Bits reduce(Bits a) const {
        for (int k = words - 1; k >= 0; --k) {
            U w = a[k];
            while (w) {
                int h = 63 - __builtin_clzll(w);
                int p = 64 * k + h;
                if (!piv[p].empty()) {
                    const auto &pv = piv[p];
                    for (int j = 0; j <= k; ++j) a[j] ^= pv[j];
                    w = a[k];
                } else {
                    w ^= 1ULL << h;
                }
            }
        }
        return a;
    }
};

// Standalone binary relation module basis generator (matches PR #96's deterministic format & SHA256).
static vector<int> treePathEdges(int x, const vector<int> &parent, const vector<int> &pe) {
    vector<int> p;
    while (parent[x] != x) { p.push_back(pe[x]); x = parent[x]; }
    return p;
}
static vector<int> cancelEdges(vector<int> a) {
    sort(a.begin(), a.end());
    vector<int> b;
    for (int x : a) {
        if (!b.empty() && b.back() == x) b.pop_back();
        else b.push_back(x);
    }
    return b;
}
static void generate_binary_basis(const string &out_path) {
    init_Q();
    cerr << "generators " << gen[0] << " " << gen[1] << " " << gen[2] << "\n";
    vector<int> parent(N, -1), pe(N, -1), todo{0};
    parent[0] = 0;
    vector<bool> tree(E);
    coord.assign(E, -1); rev.clear();
    for (int e = 0; e < E; ++e) { es[e] = e / 3; et[e] = mul(e / 3, gen[e % 3]); }
    for (size_t i = 0; i < todo.size(); ++i)
        for (int j = 0; j < 3; ++j) {
            int e = todo[i] * 3 + j, v = et[e];
            if (parent[v] < 0) { parent[v] = todo[i]; pe[v] = e; tree[e] = true; todo.push_back(v); }
        }
    assert(todo.size() == N);
    for (int e = 0; e < E; ++e) if (!tree[e]) { coord[e] = rev.size(); rev.push_back(e); }

    Gauss elim(rev.size());
    vector<vector<int>> accepted;
    size_t idx = 0;
    auto impose = [&](const vector<int> &e) -> bool {
        Bits r(elim.words, 0);
        for (int a : e) if (coord[a] >= 0) flip(r, coord[a]);
        if (!elim.add(move(r))) return false;
        accepted.push_back(e);
        return true;
    };
    auto closeQ = [&]() {
        while (idx < accepted.size()) {
            auto e = accepted[idx++];
            for (int g : gen) {
                vector<int> f; f.reserve(e.size());
                for (int a : e) f.push_back(mul(g, a / 3) * 3 + a % 3);
                impose(f);
            }
        }
    };
    auto reps = conjReps(4, false);
    cerr << "rank=" << rev.size() << " order4 classes=" << reps.size() << "\n";
    for (int q : reps) {
        vector<int> vo(N, -1), eo(E, -1), vreps, ereps;
        vector<vector<int>> members;
        for (int v = 0; v < N; ++v) if (vo[v] < 0) {
            int i = vreps.size(); vreps.push_back(v);
            int w = v; do { vo[w] = i; w = mul(q, w); } while (w != v);
        }
        for (int e = 0; e < E; ++e) if (eo[e] < 0) {
            int i = ereps.size(); ereps.push_back(e); members.push_back({});
            int f = e; do { eo[f] = i; members.back().push_back(f); f = mul(q, f / 3) * 3 + f % 3; } while (f != e);
        }
        int nv = vreps.size(), ne = ereps.size();
        vector<vector<pair<int, int>>> out(nv);
        vector<int> p(nv, -1), pp(nv, -1), tq{0}; p[0] = 0;
        for (int i = 0; i < ne; ++i) { int e = ereps[i]; out[vo[es[e]]].push_back({vo[et[e]], i}); }
        vector<bool> tr(ne);
        for (size_t i = 0; i < tq.size(); ++i)
            for (auto [v, e] : out[tq[i]]) if (p[v] < 0) { p[v] = tq[i]; pp[v] = e; tr[e] = true; tq.push_back(v); }
        assert(tq.size() == (size_t)nv);
        for (int i = 0; i < ne; ++i) if (!tr[i]) {
            int e = ereps[i];
            auto a = treePathEdges(vo[es[e]], p, pp), b = treePathEdges(vo[et[e]], p, pp);
            a.insert(a.end(), b.begin(), b.end()); a.push_back(i);
            vector<int> z;
            for (int j : cancelEdges(a)) z.insert(z.end(), members[j].begin(), members[j].end());
            impose(z);
        }
        closeQ();
        cerr << "transfer q=" << q << " rank=" << elim.rank << " remaining=" << rev.size() - elim.rank << "\n";
    }
    cerr << "final binary dim=" << rev.size() - elim.rank << "\n";
    vector<int> remain;
    for (int i = 0; i < (int)rev.size(); ++i) if (elim.piv[i].empty()) remain.push_back(i);
    ofstream f(out_path); assert(f);
    f << rev.size() << " " << remain.size() << "\n";
    for (int x : remain) f << x << " ";
    f << "\n";
    for (int i = 0; i < (int)rev.size(); ++i) if (!elim.piv[i].empty()) {
        f << i;
        for (U x : elim.piv[i]) f << " " << hex << x << dec;
        f << "\n";
    }
}

static int dim, qdim, qwords, words;
static vector<Bits> labvec, squares;
static vector<vector<int>> supports;

static inline int pairidx(int i, int j) {
    return dim + i * (2 * dim - i - 1) / 2 + j - i - 1;
}

// Add the central part of (v,0)*(w,0): diagonals v_i*w_i and off-diagonals v_j*w_i, i<j.
static inline void collect(Bits &z, const Bits &v, const vector<int> &sw) {
    for (int i : sw) {
        if (bit(v, i)) flip(z, i);
        if (i + 1 == dim) continue;
        int src = i + 1, dst = pairidx(i, i + 1), len = dim - i - 1;
        while (len) {
            int k = min(64, len), s = src >> 6, b = src & 63;
            U a = v[s] >> b;
            if (b && s + 1 < (int)v.size()) a |= v[s + 1] << (64 - b);
            if (k < 64) a &= (1ULL << k) - 1;
            int t = dst >> 6, c = dst & 63;
            z[t] ^= a << c;
            if (c && k > 64 - c) z[t + 1] ^= a >> (64 - c);
            src += k; dst += k; len -= k;
        }
    }
}

static vector<int> edgeword(const vector<int> &w) {
    vector<int> a;
    a.reserve(w.size());
    int x = 0;
    for (int g : w) {
        int k = abs(g) - 1;
        if (g > 0) {
            a.push_back(x * 3 + k + 1);
            x = mul(x, gen[k]);
        } else {
            x = mul(x, inv(gen[k]));
            a.push_back(-(x * 3 + k + 1));
        }
    }
    assert(x == 0);
    return a;
}
static int wordvalue(const vector<int> &w) {
    int x = 0;
    for (int g : w) x = mul(x, g > 0 ? gen[g - 1] : inv(gen[-g - 1]));
    return x;
}
static vector<int> winv(vector<int> a) {
    reverse(a.begin(), a.end());
    for (int &g : a) g = -g;
    return a;
}
static void append(vector<int> &a, const vector<int> &b) {
    a.insert(a.end(), b.begin(), b.end());
}
static vector<int> wpow(const vector<int> &a, int k) {
    vector<int> b;
    b.reserve(a.size() * k);
    while (k--) append(b, a);
    return b;
}
static vector<int> pathword(int x, const vector<int> &par, const vector<int> &pe, const vector<int> &rep) {
    vector<int> w;
    while (par[x] != x) {
        w.push_back(rep[pe[x]] % 3 + 1);
        x = par[x];
    }
    reverse(w.begin(), w.end());
    return w;
}

static inline vector<int> conj_edgeword(const vector<int> &e, int g) {
    vector<int> f;
    f.reserve(e.size());
    for (int t : e) {
        int a = abs(t) - 1;
        int b = mul(g, a / 3) * 3 + a % 3 + 1;
        f.push_back(t > 0 ? b : -b);
    }
    return f;
}

static void eval_central(const vector<int> &e, Bits &z) {
    z.assign(qwords, 0);
    Bits v(words, 0);
    for (int f : e) {
        int i = coord[abs(f) - 1];
        if (i < 0) continue;
        if (f < 0) xv(z, squares[i]);
        collect(z, v, supports[i]);
        xv(v, labvec[i]);
    }
    assert(zero(v));
}

struct QuotientProjector {
    int m = 0, c = 0, cwords = 0;
    vector<int> nonpiv;
    vector<Bits> img;
    int num_nibs = 0;
    vector<U> tbl;

    void build(const Gauss &ce) {
        m = ce.n;
        nonpiv.clear();
        vector<int> np_id(m, -1);
        for (int i = 0; i < m; ++i) {
            if (ce.piv[i].empty()) {
                np_id[i] = nonpiv.size();
                nonpiv.push_back(i);
            }
        }
        c = nonpiv.size();
        cwords = (c + 63) / 64;

        img.assign(m, Bits(cwords, 0));
        for (int i = 0; i < m; ++i) {
            if (np_id[i] >= 0) {
                flip(img[i], np_id[i]);
            } else {
                const auto &pv = ce.piv[i];
                for (int w = 0; w < (int)pv.size(); ++w) {
                    U mask = pv[w];
                    while (mask) {
                        int j = w * 64 + __builtin_ctzll(mask);
                        if (j != i) xv(img[i], img[j]);
                        mask &= mask - 1;
                    }
                }
            }
        }

        int mwords = (m + 63) / 64;
        num_nibs = mwords * 16;
        tbl.assign((size_t)num_nibs * 16 * cwords, 0);
        for (int nib = 0; nib < num_nibs; ++nib) {
            int base = nib * 4;
            U *slot = tbl.data() + (size_t)nib * 16 * cwords;
            for (int mask = 1; mask < 16; ++mask) {
                int lsb = __builtin_ctz(mask);
                int prev = mask ^ (1 << lsb);
                int idx = base + lsb;
                U *dst = slot + (size_t)mask * cwords;
                const U *src = slot + (size_t)prev * cwords;
                for (int w = 0; w < cwords; ++w) dst[w] = src[w];
                if (idx < m) {
                    const U *im = img[idx].data();
                    for (int w = 0; w < cwords; ++w) dst[w] ^= im[w];
                }
            }
        }
    }

    Bits project(const Bits &z) const {
        Bits out(cwords, 0);
        U * __restrict po = out.data();
        const int zw = (int)z.size();
        for (int w = 0; w < zw; ++w) {
            U val = z[w];
            if (!val) continue;
            int nib_base = w * 16;
            while (val) {
                int tz = __builtin_ctzll(val) & ~3;
                unsigned nib_val = (val >> tz) & 15u;
                const U * __restrict src = tbl.data() + ((size_t)(nib_base + (tz >> 2)) * 16 + nib_val) * cwords;
                for (int j = 0; j < cwords; ++j) po[j] ^= src[j];
                val &= ~(15ULL << tz);
            }
        }
        return out;
    }
};

static void selftest() {
    mt19937_64 rng(2049);
    long long trials = 0;
    for (int d : {1, 2, 4, 63, 64, 65, 127, 128, 129, 173}) {
        dim = d; words = (dim + 63) / 64; qdim = dim * (dim + 1) / 2; qwords = (qdim + 63) / 64;
        for (int k = 0; k < 1000; ++k) {
            Bits v(words), w(words), z(qwords), ref(qwords);
            for (U &x : v) x = rng();
            for (U &x : w) x = rng();
            if (d % 64) { v.back() &= (1ULL << (d % 64)) - 1; w.back() &= (1ULL << (d % 64)) - 1; }
            collect(z, v, supp(w));
            for (int i = 0; i < d; ++i) {
                if (bit(v, i) && bit(w, i)) flip(ref, i);
                for (int j = i + 1; j < d; ++j)
                    if (bit(v, j) && bit(w, i)) flip(ref, pairidx(i, j));
            }
            assert(z == ref);
            ++trials;
        }
    }
    for (int tc = 0; tc < 20; ++tc) {
        int n = 120, m = 90, nw = (n + 63) / 64, mw = (m + 63) / 64;
        Gauss ab(n), ce_ref(m);
        vector<Bits> cp_ref(n);
        vector<pair<Bits, Bits>> rows, seeds;
        for (int i = 0; i < 80; ++i) {
            Bits a(nw), z(mw);
            for (U &x : a) x = rng(); a.back() &= (1ULL << (n % 64)) - 1;
            for (U &x : z) x = rng(); z.back() &= (1ULL << (m % 64)) - 1;
            seeds.push_back({a, z}); rows.push_back({a, z});
        }
        for (int i = 0; i < 150; ++i) {
            Bits a(nw, 0), z(mw, 0);
            for (int j = 0; j < 5; ++j) {
                int idx = rng() % seeds.size();
                xv(a, seeds[idx].first); xv(z, seeds[idx].second);
            }
            if (i % 3 == 0) { for (U &x : z) x ^= rng(); z.back() &= (1ULL << (m % 64)) - 1; }
            rows.push_back({a, z});
        }
        for (auto [a, z] : rows) {
            bool added_ab = false;
            for (int k = nw - 1; k >= 0 && !added_ab; --k)
                while (a[k]) {
                    int h = 63 - __builtin_clzll(a[k]), p = 64 * k + h;
                    if (ab.piv[p].empty()) {
                        a.resize(k + 1); ab.piv[p] = move(a); cp_ref[p] = move(z);
                        ++ab.rank; added_ab = true; break;
                    }
                    xv(a, ab.piv[p]); xv(z, cp_ref[p]);
                }
            if (!added_ab) ce_ref.add(move(z));
        }
        vector<Bits> cp_rref(n);
        for (int p = 0; p < n; ++p) {
            if (ab.piv[p].empty()) continue;
            Bits z = cp_ref[p];
            for (int q = 0; q < p; ++q)
                if (!ab.piv[q].empty() && bit(ab.piv[p], q)) xv(z, cp_rref[q]);
            cp_rref[p] = move(z);
        }
        Gauss ce_part(m);
        for (size_t idx = 0; idx < rows.size() / 2; ++idx) {
            Bits z = rows[idx].second;
            for (int p = 0; p < n; ++p)
                if (!ab.piv[p].empty() && bit(rows[idx].first, p)) xv(z, cp_rref[p]);
            ce_part.add(move(z));
        }
        QuotientProjector proj;
        proj.build(ce_part);
        Gauss ce_small(proj.c);
        for (size_t idx = rows.size() / 2; idx < rows.size(); ++idx) {
            Bits z = rows[idx].second;
            for (int p = 0; p < n; ++p)
                if (!ab.piv[p].empty() && bit(rows[idx].first, p)) xv(z, cp_rref[p]);
            ce_small.add(proj.project(z));
        }
        assert(ce_part.rank + ce_small.rank == ce_ref.rank);
        for (int q = 0; q < 50; ++q) {
            Bits t(mw); for (U &x : t) x = rng(); t.back() &= (1ULL << (m % 64)) - 1;
            assert(zero(ce_ref.reduce(t)) == zero(ce_small.reduce(proj.project(t))));
        }
    }
    cout << "PASS " << trials << " collector comparisons + 20 RREF/QuotientProjector tests\n";
}

static vector<vector<int>> make_transfer_words(int q, const vector<int> &par, const vector<int> &pe, const vector<int> &allrep) {
    vector<int> vo(N, -1), eo(E, -1), vreps, ereps;
    for (int v = 0; v < N; ++v)
        if (vo[v] < 0) {
            int i = vreps.size(); vreps.push_back(v);
            int w = v; do { vo[w] = i; w = mul(q, w); } while (w != v);
        }
    for (int e = 0; e < E; ++e)
        if (eo[e] < 0) {
            int i = ereps.size(); ereps.push_back(e);
            int t = e; do { eo[t] = i; t = mul(q, t / 3) * 3 + t % 3; } while (t != e);
        }
    int nv = vreps.size(), ne = ereps.size();
    vector<vector<pair<int, int>>> out(nv);
    vector<int> p(nv, -1), pp(nv, -1), tq{0}; p[0] = 0;
    vector<bool> tr(ne);
    for (int i = 0; i < ne; ++i) { int e = ereps[i]; out[vo[es[e]]].push_back({vo[et[e]], i}); }
    for (size_t i = 0; i < tq.size(); ++i)
        for (auto [v, e] : out[tq[i]])
            if (p[v] < 0) { p[v] = tq[i]; pp[v] = e; tr[e] = true; tq.push_back(v); }
    assert(tq.size() == (size_t)nv);

    auto t = pathword(q, par, pe, allrep);
    assert(wordvalue(t) == q);
    auto tfourinv = winv(wpow(t, 4));
    array<int, 4> powers{0, q, mul(q, q), mul(mul(q, q), q)};

    vector<vector<int>> out_words;
    out_words.reserve(ne - nv + 1);
    for (int i = 0; i < ne; ++i) {
        if (tr[i]) continue;
        int e = ereps[i];
        auto s = pathword(vo[es[e]], p, pp, ereps);
        s.push_back(e % 3 + 1);
        append(s, winv(pathword(vo[et[e]], p, pp, ereps)));
        int g = wordvalue(s);
        int j = find(powers.begin(), powers.end(), g) - powers.begin();
        assert(j < 4);
        vector<int> w;
        if (j % 2) w = wpow(s, 4);
        else {
            append(s, winv(wpow(t, j)));
            assert(wordvalue(s) == 0);
            append(s, t);
            w = wpow(s, 4);
            append(w, tfourinv);
        }
        out_words.push_back(edgeword(w));
    }
    return out_words;
}

int main(int argc, char **argv) {
    if (argc > 1 && string(argv[1]) == "--self-test") {
        selftest();
        return 0;
    }
    if (argc > 1 && string(argv[1]) == "--gen-basis") {
        string out_path = (argc > 2) ? argv[2] : "/tmp/crown_square_binary_basis.txt";
        generate_binary_basis(out_path);
        return 0;
    }

    string basis_path = "/tmp/crown_square_binary_basis.txt";
    string save_quotient_path = "";
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--save-quotient" && i + 1 < argc) {
            save_quotient_path = argv[++i];
        } else if (arg[0] != '-') {
            basis_path = arg;
        }
    }

    auto t_start = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    };

    init_Q();
    vector<int> par(N, -1), pe(N, -1), todo{0}, allrep(E);
    iota(allrep.begin(), allrep.end(), 0);
    par[0] = 0;
    vector<bool> tree(E);
    coord.assign(E, -1); rev.clear();
    for (int e = 0; e < E; ++e) { es[e] = e / 3; et[e] = mul(e / 3, gen[e % 3]); }
    for (size_t i = 0; i < todo.size(); ++i)
        for (int j = 0; j < 3; ++j) {
            int e = todo[i] * 3 + j, v = et[e];
            if (par[v] < 0) { par[v] = todo[i]; pe[v] = e; tree[e] = true; todo.push_back(v); }
        }
    assert(todo.size() == N);
    for (int e = 0; e < E; ++e) if (!tree[e]) { coord[e] = rev.size(); rev.push_back(e); }

    ifstream f(basis_path);
    int n;
    assert(f >> n >> dim);
    assert(n == (int)rev.size());
    vector<int> rem(dim), rid(n, -1);
    for (int i = 0; i < dim; ++i) { f >> rem[i]; rid[rem[i]] = i; }
    words = (dim + 63) / 64;
    qdim = dim * (dim + 1) / 2;
    qwords = (qdim + 63) / 64;
    labvec.assign(n, Bits(words));
    for (int i = 0; i < n; ++i) {
        if (rid[i] >= 0) { flip(labvec[i], rid[i]); continue; }
        int p;
        assert(f >> p);
        assert(p == i);
        for (int j = 0; j <= p / 64; ++j) {
            U w;
            assert(f >> hex >> w >> dec);
            while (w) {
                int k = j * 64 + __builtin_ctzll(w);
                if (k != p) { assert(k < p); xv(labvec[i], labvec[k]); }
                w &= w - 1;
            }
        }
    }
    int extra;
    assert(!(f >> extra));

    squares.assign(n, Bits(qwords));
    supports.resize(n);
    for (int i = 0; i < n; ++i) {
        supports[i] = supp(labvec[i]);
        collect(squares[i], labvec[i], supports[i]);
    }

    Bits goodv(words), target(qwords);
    for (int e : {2, gen[2] * 3 + 2}) if (coord[e] >= 0) xv(goodv, labvec[coord[e]]);
    collect(target, goodv, supp(goodv));
    cerr << "[init " << fixed << setprecision(2) << elapsed() << "s] n=" << n
         << " dim=" << dim << " gamma=" << qdim << " target_supp=" << supp(goodv).size() << "\n";

    // PHASE 1: Reach full binary rank (n - dim = 30548)
    Gauss ab(n);
    vector<Bits> cp(n);
    vector<vector<int>> p1_keep;
    size_t p1_done = 0;
    auto reps4 = conjReps(4, false);
    auto reps2 = conjReps(2, false);
    cerr << "[phase1] order4_reps=" << reps4.size() << " order2_bad_reps=" << reps2.size() << "\n";

    vector<int> used_pivs;
    used_pivs.reserve(n);
    auto p1_try_add = [&](const vector<int> &e) -> bool {
        if (ab.rank == n - dim) return false;
        Bits a(ab.words, 0);
        for (int ff : e) { int i = coord[abs(ff) - 1]; if (i >= 0) flip(a, i); }
        used_pivs.clear();
        for (int k = ab.words - 1; k >= 0; --k) {
            while (a[k]) {
                int h = 63 - __builtin_clzll(a[k]);
                int p = 64 * k + h;
                if (ab.piv[p].empty()) {
                    a.resize(k + 1);
                    ab.piv[p] = move(a);
                    Bits z;
                    eval_central(e, z);
                    for (int q : used_pivs) xv(z, cp[q]);
                    cp[p] = move(z);
                    ++ab.rank;
                    p1_keep.push_back(e);
                    return true;
                }
                used_pivs.push_back(p);
                const auto &pv = ab.piv[p];
                U * __restrict pa = a.data();
                const U * __restrict ppv = pv.data();
                for (int j = 0; j <= k; ++j) pa[j] ^= ppv[j];
            }
        }
        return false;
    };

    for (int q : reps4) {
        if (ab.rank == n - dim) break;
        auto twords = make_transfer_words(q, par, pe, allrep);
        for (const auto &ew : twords) { p1_try_add(ew); if (ab.rank == n - dim) break; }
        while (p1_done < p1_keep.size() && ab.rank < n - dim) {
            auto e = p1_keep[p1_done++];
            for (int g : gen) { p1_try_add(conj_edgeword(e, g)); if (ab.rank == n - dim) break; }
        }
        cerr << "[phase1 " << elapsed() << "s] q=" << q << " ab_rank=" << ab.rank
             << "/" << (n - dim) << " p1_keep=" << p1_keep.size() << "\n";
    }
    assert(ab.rank == n - dim);

    // RREF: Compute cp_rref[p] using 8-bit Four Russians
    cerr << "[rref " << elapsed() << "s] computing exact RREF cp_rref...\n";
    vector<uint8_t> is_piv(n, 0);
    for (int p = 0; p < n; ++p) if (!ab.piv[p].empty()) is_piv[p] = 1;
    vector<Bits> cp_rref(n);
    for (int p = 0; p < n; ++p) if (is_piv[p]) cp_rref[p] = move(cp[p]);
    cp.clear(); cp.shrink_to_fit();

    int nbytes = (n + 7) / 8;
    vector<U> byte_tbl(256 * qwords);
    for (int b = 0; b < nbytes; ++b) {
        int base = b * 8, end = min(n, base + 8);
        uint8_t piv_mask = 0;
        for (int p = base; p < end; ++p) {
            if (!is_piv[p]) continue;
            piv_mask |= (uint8_t)(1u << (p - base));
            for (int q = base; q < p; ++q)
                if (is_piv[q] && bit(ab.piv[p], q)) xv(cp_rref[p], cp_rref[q]);
        }
        if (!piv_mask) continue;
        fill(byte_tbl.begin(), byte_tbl.begin() + qwords, 0);
        for (int mask = 1; mask < 256; ++mask) {
            if (mask & ~piv_mask) continue;
            int lsb = __builtin_ctz(mask), prev = mask ^ (1 << lsb);
            U *dst = byte_tbl.data() + (size_t)mask * qwords;
            const U *src = byte_tbl.data() + (size_t)prev * qwords;
            const U *addv = cp_rref[base + lsb].data();
            for (int j = 0; j < qwords; ++j) dst[j] = src[j] ^ addv[j];
        }
        int word_idx = b >> 3, shift = (b & 7) * 8;
        #pragma omp parallel for schedule(static)
        for (int p = end; p < n; ++p) {
            if (!is_piv[p] || word_idx >= (int)ab.piv[p].size()) continue;
            uint8_t val = (uint8_t)((ab.piv[p][word_idx] >> shift) & 255u) & piv_mask;
            if (!val) continue;
            U * __restrict dst = cp_rref[p].data();
            const U * __restrict src = byte_tbl.data() + (size_t)val * qwords;
            for (int j = 0; j < qwords; ++j) dst[j] ^= src[j];
        }
    }
    {
        Bits z;
        for (size_t idx = 0; idx < p1_keep.size(); idx += max<size_t>(1, p1_keep.size() / 200)) {
            eval_central(p1_keep[idx], z);
            for (int ff : p1_keep[idx]) {
                int i = coord[abs(ff) - 1];
                if (i >= 0 && is_piv[i]) xv(z, cp_rref[i]);
            }
            assert(zero(z));
        }
    }
    ab.piv.clear(); ab.piv.shrink_to_fit();
    cerr << "[rref " << elapsed() << "s] RREF verified and ab.piv freed!\n";

    // PHASE 2 & 3: Exact central closure using RREF + QuotientProjector
    Gauss ce(qdim);
    bool projected = false;
    QuotientProjector proj;
    Gauss ce_small;
    vector<Bits> cp_proj;
    Bits target_proj;
    vector<vector<int>> ce_keep;
    size_t ce_done = 0;
    long long total_rows = 0;

    auto ce_rank = [&]() -> int { return projected ? (ce.rank + ce_small.rank) : ce.rank; };
    auto is_killed = [&]() -> bool {
        if (projected) return zero(ce_small.reduce(target_proj));
        return zero(ce.reduce(target));
    };

    auto switch_to_projected = [&]() {
        assert(!projected);
        cerr << "[proj " << elapsed() << "s] switching to QuotientProjector at ce_rank=" << ce.rank
             << " (codim=" << (qdim - ce.rank) << ")...\n";
        proj.build(ce);
        ce_small = Gauss(proj.c);
        target_proj = proj.project(target);
        cp_proj.resize(n);
        #pragma omp parallel for schedule(static)
        for (int p = 0; p < n; ++p) if (is_piv[p]) cp_proj[p] = proj.project(cp_rref[p]);
        cp_rref.clear(); cp_rref.shrink_to_fit();
        ce.piv.clear(); ce.piv.shrink_to_fit();
        projected = true;
        cerr << "[proj " << elapsed() << "s] ready! cwords=" << proj.cwords
             << " target=" << (is_killed() ? "KILLED" : "SURVIVES") << "\n";
    };

    Bits zbuf;
    auto add_word = [&](const vector<int> &e) -> bool {
        ++total_rows;
        eval_central(e, zbuf);
        if (!projected) {
            for (int ff : e) { int i = coord[abs(ff) - 1]; if (i >= 0 && is_piv[i]) xv(zbuf, cp_rref[i]); }
            if (ce.add(zbuf)) { ce_keep.push_back(e); return true; }
            return false;
        } else {
            Bits zp = proj.project(zbuf);
            for (int ff : e) { int i = coord[abs(ff) - 1]; if (i >= 0 && is_piv[i]) xv(zp, cp_proj[i]); }
            if (ce_small.add(move(zp))) { ce_keep.push_back(e); return true; }
            return false;
        }
    };

    auto close_ce = [&]() -> bool {
        while (ce_done < ce_keep.size()) {
            auto e = ce_keep[ce_done++];
            for (int g : gen) if (add_word(conj_edgeword(e, g)) && is_killed()) return true;
            if (!projected && ce.rank >= 14000) {
                switch_to_projected();
                if (is_killed()) return true;
            }
            if (ce_done % 2000 == 0) {
                cerr << "[close " << elapsed() << "s] " << ce_done << "/" << ce_keep.size()
                     << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
                if (is_killed()) return true;
            }
        }
        return is_killed();
    };

    // 2a. All 315 forbidden involution constants
    for (int q = 1; q < N; ++q)
        if (mul(q, q) == 0 && !good(q)) add_word(edgeword(wpow(pathword(q, par, pe, allrep), 4)));
    cerr << "[phase2a " << elapsed() << "s] constants ce_rank=" << ce_rank()
         << " rows=" << total_rows << " target=" << (is_killed() ? "KILLED" : "SURVIVES") << "\n";
    if (is_killed()) { cout << "KILLED at constants\n"; return 0; }

    // 2b. Conjugates of all p1_keep words
    for (size_t idx = 0; idx < p1_keep.size(); ++idx) {
        for (int g : gen) add_word(conj_edgeword(p1_keep[idx], g));
        if (!projected && ce.rank >= 14000) {
            switch_to_projected();
            if (is_killed()) { cout << "KILLED at p1_keep conjugates\n"; return 0; }
        }
        if ((idx + 1) % 5000 == 0) {
            cerr << "[phase2b " << elapsed() << "s] p1_conj " << (idx + 1) << "/" << p1_keep.size()
                 << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
            if (is_killed()) { cout << "KILLED at p1_keep conjugates\n"; return 0; }
        }
    }
    p1_keep.clear(); p1_keep.shrink_to_fit();
    if (!projected && ce.rank >= 13500) switch_to_projected();
    if (close_ce()) { cout << "KILLED at phase2b closure ce_rank=" << ce_rank() << " rows=" << total_rows << "\n"; return 0; }
    cerr << "[phase2b " << elapsed() << "s] DONE p1_conj closure ce_rank=" << ce_rank()
         << " rows=" << total_rows << " target=SURVIVES\n";

    // 2c. All 15 order-4 transfer seed loops + F-closure
    for (int q : reps4) {
        auto twords = make_transfer_words(q, par, pe, allrep);
        for (const auto &ew : twords) {
            if (add_word(ew) && is_killed()) {
                cout << "KILLED at transfer q=" << q << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
                return 0;
            }
            if (!projected && ce.rank >= 14000) {
                switch_to_projected();
                if (is_killed()) {
                    cout << "KILLED at transfer q=" << q << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
                    return 0;
                }
            }
        }
        if (close_ce()) {
            cout << "KILLED at transfer closure q=" << q << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
            return 0;
        }
        cerr << "[phase2c " << elapsed() << "s] DONE transfer q=" << q
             << " ce_rank=" << ce_rank() << " rows=" << total_rows << " target=SURVIVES\n";
    }

    if (!projected) switch_to_projected();

    // PHASE 3: Constant, single, and ordered pair fourth powers on basis lifts of U
    vector<vector<int>> basisword(dim);
    for (int i = 0; i < dim; ++i) {
        int e = rev[rem[i]];
        auto w = pathword(es[e], par, pe, allrep);
        w.push_back(e % 3 + 1);
        append(w, winv(pathword(et[e], par, pe, allrep)));
        assert(wordvalue(w) == 0);
        basisword[i] = move(w);
    }

    vector<int> bad = reps2;
    bad.insert(bad.end(), reps4.begin(), reps4.end());
    cerr << "[phase3 " << elapsed() << "s] starting pair closure for " << bad.size() << " bad conjugacy reps...\n";

    for (int q : bad) {
        auto t = pathword(q, par, pe, allrep);
        if (add_word(edgeword(wpow(t, 4))) && is_killed()) {
            cout << "KILLED at pair-const q=" << q << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
            return 0;
        }
        for (int i = 0; i < dim; ++i) {
            auto w = basisword[i];
            append(w, t);
            if (add_word(edgeword(wpow(w, 4))) && is_killed()) {
                cout << "KILLED at pair-single q=" << q << " i=" << i << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
                return 0;
            }
            for (int j = 0; j < dim; ++j) {
                auto z = basisword[i];
                append(z, basisword[j]);
                append(z, t);
                if (add_word(edgeword(wpow(z, 4))) && is_killed()) {
                    cout << "KILLED at pair q=" << q << " i=" << i << " j=" << j << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
                    return 0;
                }
            }
        }
        if (close_ce()) {
            cout << "KILLED at pair-closure q=" << q << " ce_rank=" << ce_rank() << " rows=" << total_rows << "\n";
            return 0;
        }
        cerr << "[phase3 " << elapsed() << "s] PAIR DONE q=" << q
             << " ce_rank=" << ce_rank() << " rows=" << total_rows << " target=SURVIVES\n";
    }

    assert(ce_done == ce_keep.size());
    cout << "COMPLETE SURVIVES ab_rank=" << (n - dim) << " ce_rank=" << ce_rank()
         << " rows=" << total_rows << " elapsed=" << elapsed() << "s\n";

    // Optionally save exact surviving quotient data for crown_counterexample_g0.cpp
    if (!save_quotient_path.empty()) {
        QuotientProjector proj2;
        proj2.build(ce_small);
        int Cdim = proj2.c, Cwords = proj2.cwords;
        vector<Bits> Phi_gamma(qdim);
        for (int i = 0; i < qdim; ++i) Phi_gamma[i] = proj2.project(proj.img[i]);
        vector<Bits> Phi_cp(n, Bits(Cwords, 0));
        for (int p = 0; p < n; ++p) if (is_piv[p]) Phi_cp[p] = proj2.project(cp_proj[p]);
        Bits target_C = proj2.project(target_proj);
        assert(!zero(target_C));

        ofstream out(save_quotient_path, ios::binary);
        assert(out);
        auto write_int = [&](int x) { out.write((char *)&x, sizeof(x)); };
        auto write_bits = [&](const Bits &b) { out.write((char *)b.data(), b.size() * sizeof(U)); };
        write_int(n); write_int(dim); write_int(qdim); write_int(Cdim);
        write_bits(goodv); write_bits(target_C);
        // Reserve U_act and C_act slots (crown_counterexample_g0 recomputes exact U_act/C_act directly)
        Bits zero_u(words, 0), zero_c(Cwords, 0);
        for (int gi = 0; gi < 3; ++gi) for (int i = 0; i < dim; ++i) write_bits(zero_u);
        for (int gi = 0; gi < 3; ++gi) for (int k = 0; k < Cdim; ++k) write_bits(zero_c);
        for (int i = 0; i < qdim; ++i) write_bits(Phi_gamma[i]);
        for (int p = 0; p < n; ++p) write_bits(Phi_cp[p]);
        out.close();
        cerr << "[saved " << elapsed() << "s] " << save_quotient_path << " (Cdim=" << Cdim << ")\n";
    }
    return 0;
}
