#include <bits/stdc++.h>
using namespace std;
using U = uint64_t;
using Bits = vector<U>;

static int fm(int a, int b) { int r = 0; while (b) { if (b & 1) r ^= a; b >>= 1; a <<= 1; if (a & 4) a ^= 7; } return r; }
using Mat = array<int, 4>;
static Mat mm(Mat x, Mat y) {
    return { fm(x[0],y[0])^fm(x[1],y[2]), fm(x[0],y[1])^fm(x[1],y[3]),
             fm(x[2],y[0])^fm(x[3],y[2]), fm(x[2],y[1])^fm(x[3],y[3]) };
}
static const int N = 15360, D = 3, E = N * D;
static vector<Mat> H; static map<Mat, int> hi;
static int hm[60][60], act[60][256], iv[60];
static inline int mul(int x, int y) { return (hm[x >> 8][y >> 8] << 8) | ((x & 255) ^ act[x >> 8][y & 255]); }
static inline int inv(int x) { int h = iv[x >> 8]; return h * 256 + act[h][x & 255]; }
static int ord(int g) { int x = g, k = 1; while (x) { x = mul(x, g); ++k; } return k; }
static bool good(int x) { return !(x >> 8) && (fm(x & 3, (x >> 6) & 3) ^ fm((x >> 2) & 3, (x >> 4) & 3)); }
static vector<int> gen;
static void init_Q() {
    Mat I = {1, 0, 0, 1}; H.push_back(I);
    for (int a = 0; a < 4; ++a) for (int b = 0; b < 4; ++b) for (int c = 0; c < 4; ++c) for (int d = 0; d < 4; ++d) {
        Mat x = {a, b, c, d}; if (x != I && (fm(a, d) ^ fm(b, c)) == 1) H.push_back(x);
    }
    for (int h = 0; h < 60; ++h) hi[H[h]] = h;
    for (int h = 0; h < 60; ++h) {
        for (int k = 0; k < 60; ++k) { hm[h][k] = hi[mm(H[h], H[k])]; if (!hm[h][k]) iv[h] = k; }
        for (int w = 0; w < 256; ++w) {
            auto [a, b, c, d] = H[h];
            int x = w & 3, y = (w >> 2) & 3, z = (w >> 4) & 3, t = (w >> 6) & 3;
            act[h][w] = (fm(a, x) ^ fm(b, y)) | ((fm(c, x) ^ fm(d, y)) << 2)
                      | ((fm(a, z) ^ fm(b, t)) << 4) | ((fm(c, z) ^ fm(d, t)) << 6);
        }
    }
    for (int a = 1; a < 60 && gen.empty(); ++a) if (ord(a * 256) == 3)
        for (int b = 1; b < 60 && gen.empty(); ++b) if (ord(b * 256) == 5) {
            vector<int> q{0}; bool seen[60] = {true};
            for (size_t i = 0; i < q.size(); ++i) for (int g : {a, b}) {
                int x = hm[q[i]][g]; if (!seen[x]) seen[x] = true, q.push_back(x);
            }
            if (q.size() == 60) gen = {a * 256, b * 256, 65};
        }
}
static vector<int> conjReps(int order, bool wantgood) {
    vector<bool> seen(N); vector<int> out;
    for (int q = 1; q < N; ++q) if (!seen[q] && ord(q) == order && good(q) == wantgood) {
        out.push_back(q); vector<int> todo{q}; seen[q] = true;
        for (size_t i = 0; i < todo.size(); ++i) for (int g : gen) {
            int y = mul(mul(g, todo[i]), inv(g)); if (!seen[y]) seen[y] = true, todo.push_back(y);
        }
    }
    return out;
}
static inline void xv(Bits &a, const Bits &b) { for (size_t i = 0; i < b.size(); ++i) a[i] ^= b[i]; }
static inline bool bit(const Bits &a, int i) { return (a[i >> 6] >> (i & 63)) & 1ULL; }
static inline void flip(Bits &a, int i) { a[i >> 6] ^= 1ULL << (i & 63); }
static vector<int> supp(const Bits &a) {
    vector<int> s;
    for (int i = 0; i < (int)a.size(); ++i)
        for (U w = a[i]; w; w &= w - 1) s.push_back(i * 64 + __builtin_ctzll(w));
    return s;
}
static bool zero(const Bits &a) { for (U w : a) if (w) return false; return true; }

struct Gauss {
    int n, words, rank = 0;
    vector<Bits> piv;
    Gauss(int n = 0) : n(n), words((n + 63) / 64), piv(n) {}
    bool add(Bits r) {
        for (int k = words - 1; k >= 0; --k) while (r[k]) {
            int h = 63 - __builtin_clzll(r[k]), p = 64 * k + h;
            if (piv[p].empty()) { r.resize(k + 1); piv[p] = move(r); ++rank; return true; }
            const auto &a = piv[p];
            for (int j = 0; j <= k; ++j) r[j] ^= a[j];
        }
        return false;
    }
    Bits reduce(Bits a) const {
        for (int k = words - 1; k >= 0; --k) {
            U w = a[k];
            while (w) {
                int h = 63 - __builtin_clzll(w), p = 64 * k + h;
                if (!piv[p].empty()) { const auto &pv = piv[p]; for (int j = 0; j <= k; ++j) a[j] ^= pv[j]; w = a[k]; }
                else w ^= 1ULL << h;
            }
        }
        return a;
    }
};

static int dim, qdim, qwords, words;
static inline int pairidx(int i, int j) { return dim + i * (2 * dim - i - 1) / 2 + j - i - 1; }
static inline void collect(Bits &z, const Bits &v, const vector<int> &sw) {
    for (int i : sw) {
        if (bit(v, i)) flip(z, i);
        if (i + 1 == dim) continue;
        int src = i + 1, dst = pairidx(i, i + 1), len = dim - i - 1;
        while (len) {
            int k = min(64, len), s = src >> 6, b = src & 63;
            U a = v[s] >> b; if (b && s + 1 < (int)v.size()) a |= v[s + 1] << (64 - b);
            if (k < 64) a &= (1ULL << k) - 1;
            int t = dst >> 6, c = dst & 63;
            z[t] ^= a << c; if (c && k > 64 - c) z[t + 1] ^= a >> (64 - c);
            src += k; dst += k; len -= k;
        }
    }
}
static vector<int> es(E), et(E), coord(E, -1), rev;
static vector<int> edgeword(const vector<int> &w) {
    vector<int> a; a.reserve(w.size()); int x = 0;
    for (int g : w) {
        int k = abs(g) - 1;
        if (g > 0) { a.push_back(x * 3 + k + 1); x = mul(x, gen[k]); }
        else { x = mul(x, inv(gen[k])); a.push_back(-(x * 3 + k + 1)); }
    }
    assert(x == 0); return a;
}
static vector<int> winv(vector<int> a) { reverse(a.begin(), a.end()); for (int &g : a) g = -g; return a; }
static void append(vector<int> &a, const vector<int> &b) { a.insert(a.end(), b.begin(), b.end()); }
static vector<int> pathword(int x, const vector<int> &par, const vector<int> &pe, const vector<int> &rep) {
    vector<int> w; while (par[x] != x) { w.push_back(rep[pe[x]] % 3 + 1); x = par[x]; }
    reverse(w.begin(), w.end()); return w;
}
static inline vector<int> conj_edgeword(const vector<int> &e, int g) {
    vector<int> f; f.reserve(e.size());
    for (int t : e) { int a = abs(t) - 1; int b = mul(g, a / 3) * 3 + a % 3 + 1; f.push_back(t > 0 ? b : -b); }
    return f;
}

int main(int argc, char **argv) {
    init_Q();
    vector<int> par(N, -1), pe(N, -1), todo{0}, allrep(E); iota(allrep.begin(), allrep.end(), 0); par[0] = 0;
    vector<bool> tree(E);
    for (int e = 0; e < E; ++e) { es[e] = e / 3; et[e] = mul(e / 3, gen[e % 3]); }
    for (size_t i = 0; i < todo.size(); ++i) for (int j = 0; j < 3; ++j) {
        int e = todo[i] * 3 + j, v = et[e];
        if (par[v] < 0) { par[v] = todo[i]; pe[v] = e; tree[e] = true; todo.push_back(v); }
    }
    for (int e = 0; e < E; ++e) if (!tree[e]) { coord[e] = rev.size(); rev.push_back(e); }

    ifstream f(argc > 1 ? argv[1] : "/tmp/pr96/crown_square_binary_basis.txt");
    int n; assert(f >> n >> dim);
    vector<int> rem(dim), rid(n, -1); for (int i = 0; i < dim; ++i) { f >> rem[i]; rid[rem[i]] = i; }
    words = (dim + 63) / 64; qdim = dim * (dim + 1) / 2; qwords = (qdim + 63) / 64;
    vector<Bits> labvec(n, Bits(words, 0));
    for (int i = 0; i < n; ++i) {
        if (rid[i] >= 0) { flip(labvec[i], rid[i]); continue; }
        int p; assert(f >> p && p == i);
        for (int j = 0; j <= p / 64; ++j) {
            U w; assert(f >> hex >> w >> dec);
            while (w) { int k = j * 64 + __builtin_ctzll(w); if (k != p) xv(labvec[i], labvec[k]); w &= w - 1; }
        }
    }
    vector<Bits> squares(n, Bits(qwords, 0));
    vector<vector<int>> supports(n);
    for (int i = 0; i < n; ++i) { supports[i] = supp(labvec[i]); collect(squares[i], labvec[i], supports[i]); }

    ifstream in(argc > 2 ? argv[2] : "/tmp/pr96/quotient_621.bin", ios::binary);
    int n2, dim2, qdim2, Cdim;
    in.read((char*)&n2, sizeof(int)); in.read((char*)&dim2, sizeof(int));
    in.read((char*)&qdim2, sizeof(int)); in.read((char*)&Cdim, sizeof(int));
    int Cwords = (Cdim + 63) / 64;
    auto read_bits = [&](int w) { Bits b(w); in.read((char*)b.data(), w * sizeof(U)); return b; };
    Bits goodv = read_bits(words), target_C = read_bits(Cwords);
    for (int gi = 0; gi < 3; ++gi) for (int i = 0; i < dim; ++i) read_bits(words);
    for (int gi = 0; gi < 3; ++gi) for (int k = 0; k < Cdim; ++k) read_bits(Cwords);
    vector<Bits> Phi_gamma(qdim); for (int i = 0; i < qdim; ++i) Phi_gamma[i] = read_bits(Cwords);
    vector<Bits> Phi_cp(n); for (int p = 0; p < n; ++p) Phi_cp[p] = read_bits(Cwords);
    in.close();

    vector<vector<int>> basis_ew(dim);
    vector<vector<Bits>> U_act(3, vector<Bits>(dim, Bits(words, 0)));
    for (int i = 0; i < dim; ++i) {
        int e = rev[rem[i]]; auto w = pathword(es[e], par, pe, allrep);
        w.push_back(e % 3 + 1); append(w, winv(pathword(et[e], par, pe, allrep)));
        basis_ew[i] = edgeword(w);
        for (int gi = 0; gi < 3; ++gi) {
            Bits v(words, 0);
            for (int ff : conj_edgeword(basis_ew[i], gen[gi])) { int idx = coord[abs(ff) - 1]; if (idx >= 0) xv(v, labvec[idx]); }
            U_act[gi][i] = move(v);
        }
    }

    // Build C/(Q-1)C, U0 (seed=0), lambda, N0 (dim 35)
    vector<int> c_preimage(Cdim, -1);
    for (int idx = 0; idx < qdim; ++idx) { auto s = supp(Phi_gamma[idx]); if (s.size() == 1 && c_preimage[s[0]] < 0) c_preimage[s[0]] = idx; }
    auto act_gamma_to_C = [&](int gi, int idx) -> Bits {
        Bits z(qwords, 0);
        if (idx < dim) { const Bits &v = U_act[gi][idx]; collect(z, v, supp(v)); }
        else {
            int rem_idx = idx - dim, i = 0; while (rem_idx >= dim - 1 - i) { rem_idx -= (dim - 1 - i); ++i; }
            int j = i + 1 + rem_idx;
            collect(z, U_act[gi][i], supp(U_act[gi][j])); collect(z, U_act[gi][j], supp(U_act[gi][i]));
        }
        Bits out(Cwords, 0);
        for (int w = 0; w < qwords; ++w) for (U m = z[w]; m; m &= m - 1) xv(out, Phi_gamma[w * 64 + __builtin_ctzll(m)]);
        return out;
    };
    Gauss qm1(Cdim);
    for (int gi = 0; gi < 3; ++gi) for (int k = 0; k < Cdim; ++k) { Bits d = act_gamma_to_C(gi, c_preimage[k]); flip(d, k); qm1.add(move(d)); }
    vector<int> np; vector<int> np_id(Cdim, -1);
    for (int k = 0; k < Cdim; ++k) if (qm1.piv[k].empty()) { np_id[k] = np.size(); np.push_back(k); }
    int D0 = np.size(), D0w = (D0 + 63) / 64;
    vector<Bits> C_to_D0(Cdim, Bits(D0w, 0));
    for (int k = 0; k < Cdim; ++k) {
        if (np_id[k] >= 0) flip(C_to_D0[k], np_id[k]);
        else for (int w = 0; w < (int)qm1.piv[k].size(); ++w)
            for (U m = qm1.piv[k][w]; m; m &= m - 1) { int j = w * 64 + __builtin_ctzll(m); if (j != k) xv(C_to_D0[k], C_to_D0[j]); }
    }
    auto proj_D0 = [&](const Bits &v) { Bits out(D0w, 0); for (int w = 0; w < Cwords; ++w) for (U m = v[w]; m; m &= m - 1) xv(out, C_to_D0[w * 64 + __builtin_ctzll(m)]); return out; };
    vector<Bits> sq_D0(dim); vector<vector<Bits>> br_D0(dim, vector<Bits>(dim, Bits(D0w, 0)));
    for (int i = 0; i < dim; ++i) sq_D0[i] = proj_D0(Phi_gamma[i]);
    for (int i = 0; i < dim; ++i) for (int j = i + 1; j < dim; ++j) br_D0[i][j] = br_D0[j][i] = proj_D0(Phi_gamma[pairidx(i, j)]);
    Bits target_D0 = proj_D0(target_C);
    auto eval_sq_D0 = [&](const Bits &u) { auto s = supp(u); Bits out(D0w, 0); for (size_t a = 0; a < s.size(); ++a) { xv(out, sq_D0[s[a]]); for (size_t b = a + 1; b < s.size(); ++b) xv(out, br_D0[s[a]][s[b]]); } return out; };
    auto eval_br_D0 = [&](const Bits &u, int j) { Bits out(D0w, 0); for (int a : supp(u)) xv(out, br_D0[a][j]); return out; };

    Gauss U0(dim), K_D0(D0);
    auto try_add_U0 = [&](const Bits &v) -> bool {
        if (zero(U0.reduce(v))) return false;
        Gauss U1 = U0, K1 = K_D0; vector<Bits> q;
        if (U1.add(v)) q.push_back(v);
        for (size_t qi = 0; qi < q.size(); ++qi) {
            const Bits &u = q[qi]; K1.add(eval_sq_D0(u));
            for (int j = 0; j < dim; ++j) K1.add(eval_br_D0(u, j));
            if (zero(K1.reduce(target_D0))) return false;
            for (int gi = 0; gi < 3; ++gi) { Bits nxt(words, 0); for (int b : supp(u)) xv(nxt, U_act[gi][b]); if (U1.add(nxt)) q.push_back(move(nxt)); }
        }
        U0 = move(U1); K_D0 = move(K1); return true;
    };
    for (int i = 0; i < dim; ++i) { Bits u(words, 0); flip(u, i); try_add_U0(u); }

    Bits rt = K_D0.reduce(target_D0);
    int tbit = -1; for (int k = D0 - 1; k >= 0; --k) if (bit(rt, k)) { tbit = k; break; }
    Gauss L_ker = K_D0;
    for (int k = 0; k < D0; ++k) if (k != tbit && L_ker.piv[k].empty()) { Bits u(D0w, 0); flip(u, k); L_ker.add(move(u)); }
    auto lam_C = [&](const Bits &v) -> int { return !zero(L_ker.reduce(proj_D0(v))); };
    vector<uint8_t> lam_gamma(qdim), lam_cp(n);
    for (int i = 0; i < qdim; ++i) lam_gamma[i] = lam_C(Phi_gamma[i]);
    for (int p = 0; p < n; ++p) lam_cp[p] = lam_C(Phi_cp[p]);

    auto eval_Kbar = [&](const vector<int> &e) -> pair<Bits, int> {
        Bits z(qwords, 0), v(words, 0); int cbit = 0;
        for (int ff : e) {
            int i = coord[abs(ff) - 1]; if (i < 0) continue;
            if (ff < 0) xv(z, squares[i]); collect(z, v, supports[i]); xv(v, labvec[i]); cbit ^= lam_cp[i];
        }
        for (int w = 0; w < qwords; ++w) for (U m = z[w]; m; m &= m - 1) cbit ^= lam_gamma[w * 64 + __builtin_ctzll(m)];
        return {v, cbit};
    };
    vector<vector<int>> c_act(3, vector<int>(dim, 0));
    for (int i = 0; i < dim; ++i) for (int gi = 0; gi < 3; ++gi)
        c_act[gi][i] = eval_Kbar(conj_edgeword(basis_ew[i], gen[gi])).second;

    vector<Bits> u0_basis; vector<int> u_rem_idx;
    for (int i = 0; i < dim; ++i) {
        if (!U0.piv[i].empty()) { Bits v = U0.piv[i]; v.resize(words, 0); u0_basis.push_back(v); }
        else u_rem_idx.push_back(i);
    }
    int k0 = u0_basis.size();
    vector<int> piv_idx(k0);
    for (int r = 0; r < k0; ++r) for (int i = dim - 1; i >= 0; --i) if (bit(u0_basis[r], i)) { piv_idx[r] = i; break; }
    auto lam_c = [&](const Bits &u, const Bits &v) -> int {
        Bits z(qwords, 0); collect(z, u, supp(v)); int r = 0;
        for (int w = 0; w < qwords; ++w) for (U m = z[w]; m; m &= m - 1) r ^= lam_gamma[w * 64 + __builtin_ctzll(m)];
        return r;
    };
    auto mul_Kbar = [&](pair<Bits, int> x, pair<Bits, int> y) -> pair<Bits, int> { int cb = x.second ^ y.second ^ lam_c(x.first, y.first); xv(x.first, y.first); return {x.first, cb}; };
    auto act_Kbar = [&](int gi, const pair<Bits, int> &x) -> pair<Bits, int> {
        pair<Bits, int> res = {Bits(words, 0), x.second};
        for (int i : supp(x.first)) res = mul_Kbar(res, {U_act[gi][i], c_act[gi][i]});
        return res;
    };
    int Zdim = k0 + 1, Zwords = (Zdim + 63) / 64;
    auto to_Z1_coords = [&](pair<Bits, int> x) -> Bits {
        Bits coords(Zwords, 0);
        for (int r = k0 - 1; r >= 0; --r) if (bit(x.first, piv_idx[r])) { flip(coords, r); x = mul_Kbar(x, {u0_basis[r], 0}); }
        assert(zero(x.first)); if (x.second) flip(coords, k0); return coords;
    };
    vector<vector<Bits>> Z1_act(3, vector<Bits>(Zdim, Bits(Zwords, 0)));
    for (int gi = 0; gi < 3; ++gi) { for (int r = 0; r < k0; ++r) Z1_act[gi][r] = to_Z1_coords(act_Kbar(gi, {u0_basis[r], 0})); flip(Z1_act[gi][k0], k0); }
    auto apply_Z1 = [&](int gi, const Bits &v) { Bits out(Zwords, 0); for (int r : supp(v)) xv(out, Z1_act[gi][r]); return out; };
    Bits Z_unit(Zwords, 0); flip(Z_unit, k0);
    Gauss N0(Zdim);
    auto try_add_N0 = [&](const Bits &v) -> bool {
        if (zero(N0.reduce(v))) return false;
        Gauss N1 = N0; vector<Bits> q; if (N1.add(v)) q.push_back(v);
        for (size_t i = 0; i < q.size(); ++i) for (int gi = 0; gi < 3; ++gi) {
            Bits w = apply_Z1(gi, q[i]);
            if (N1.add(w)) { q.push_back(move(w)); if (zero(N1.reduce(Z_unit))) return false; }
        }
        if (zero(N1.reduce(Z_unit))) return false;
        N0 = move(N1); return true;
    };
    for (int r = 0; r < k0; ++r) { Bits u(Zwords, 0); flip(u, r); try_add_N0(u); }
    mt19937_64 rng(2049);
    for (int trial = 0; trial < 2000; ++trial) {
        Bits v(Zwords, 0); for (int r = 0; r < Zdim; ++r) if (N0.piv[r].empty() && (rng() & 1)) flip(v, r);
        try_add_N0(v);
    }

    vector<int> z_np; vector<int> z_np_id(Zdim, -1);
    for (int r = 0; r < Zdim; ++r) if (N0.piv[r].empty()) { z_np_id[r] = z_np.size(); z_np.push_back(r); }
    int Zrem = z_np.size();
    vector<U> Z1_to_mask(Zdim, 0);
    for (int r = 0; r < Zdim; ++r) {
        if (z_np_id[r] >= 0) Z1_to_mask[r] = 1ULL << z_np_id[r];
        else for (int w = 0; w < (int)N0.piv[r].size(); ++w)
            for (U m = N0.piv[r][w]; m; m &= m - 1) { int j = w * 64 + __builtin_ctzll(m); if (j != r) Z1_to_mask[r] ^= Z1_to_mask[j]; }
    }
    auto proj_Z1 = [&](const Bits &v) -> U { U out = 0; for (int r : supp(v)) out ^= Z1_to_mask[r]; return out; };
    auto make_B = [&](int u3) -> pair<Bits, int> { Bits u(words, 0); for (int a = 0; a < 3; ++a) if ((u3 >> a) & 1) flip(u, u_rem_idx[a]); return {u, 0}; };
    auto inv_Kbar = [&](pair<Bits, int> x) -> pair<Bits, int> { return {x.first, x.second ^ lam_c(x.first, x.first)}; };
    U coc_K[8][8];
    for (int a = 0; a < 8; ++a) for (int b = 0; b < 8; ++b)
        coc_K[a][b] = proj_Z1(to_Z1_coords(mul_Kbar(inv_Kbar(make_B(a ^ b)), mul_Kbar(make_B(a), make_B(b)))));
    auto mul_K0 = [&](U x, U y) -> U { int a = x & 7, b = y & 7; return ((x ^ y) & 7ULL) | (((x >> 3) ^ (y >> 3) ^ coc_K[a][b]) << 3); };
    auto inv_K0 = [&](U x) -> U { return mul_K0(x, mul_K0(x, x)); }; // since exp(K0) | 4!
    auto to_K0 = [&](pair<Bits, int> x) -> U {
        Bits rem_u = U0.reduce(x.first); int u3 = 0;
        for (int a = 0; a < 3; ++a) if (bit(rem_u, u_rem_idx[a])) u3 |= (1 << a);
        return (U)u3 | (proj_Z1(to_Z1_coords(mul_Kbar(inv_Kbar(make_B(u3)), x))) << 3);
    };

    // Build exact Q-action on K0 (3 generators acting on 38 basis elements of K0)
    // Basis of K0: b_a = (1<<a) for a=0..2 (u3 part), and z_r = (1<<(3+r)) for r=0..34 (Z0 part)!
    vector<vector<U>> K0_act(3, vector<U>(3 + Zrem, 0));
    for (int gi = 0; gi < 3; ++gi) {
        for (int a = 0; a < 3; ++a) K0_act[gi][a] = to_K0(act_Kbar(gi, make_B(1 << a)));
        for (int r = 0; r < Zrem; ++r) {
            int zr = z_np[r];
            Bits v(Zwords, 0); flip(v, zr);
            K0_act[gi][3 + r] = proj_Z1(apply_Z1(gi, v)) << 3;
        }
    }
    auto act_K0 = [&](int gi, U x) -> U {
        U res = 0;
        for (int b = 0; b < 3 + Zrem; ++b) if ((x >> b) & 1ULL) res = mul_K0(res, K0_act[gi][b]);
        return res;
    };

    // Build L_j = (gen[j], sigma[j]) in K0 \wr Q
    vector<vector<int>> sq_words(N);
    for (int q = 0; q < N; ++q) sq_words[q] = pathword(q, par, pe, allrep);
    vector<vector<U>> sigma(3, vector<U>(N, 0));
    for (int gi = 0; gi < 3; ++gi) {
        for (int q = 0; q < N; ++q) {
            auto w = winv(sq_words[mul(gen[gi], q)]); w.push_back(gi + 1); append(w, sq_words[q]);
            sigma[gi][q] = to_K0(eval_Kbar(edgeword(w)));
        }
    }

    // Build phi_k(q) = s(q)^{-1} k s(q) for all 38 basis elements k of K0, and ALL q in Q!
    // Use BFS on Q: phi_k(0) = k; if q' = q * gen[gi], then s(q')^{-1} k s(q') = act(inv(gen[gi]), phi_k(q))!
    // Wait: s(q') = s(q) * gen[gi] in BFS tree! So s(q')^{-1} k s(q') = gen[gi]^{-1} (s(q)^{-1} k s(q)) gen[gi]!
    // Let's compute K0_act_inv[gi] (inverse of K0_act[gi], since orders are 3, 5, 2: inv = pow(ord-1))!
    // Compute true inverse of act_K0(gi, .) (since K0 has class 2, g^{2*ord} is central in K0, so order divides 2*ord!)
    int g_ords[3] = {3, 5, 2};
    auto act_K0_inv = [&](int gi, U x) -> U {
        U y = x;
        for (int s = 0; s < 2 * g_ords[gi] - 1; ++s) y = act_K0(gi, y);
        assert(act_K0(gi, y) == x);
        return y;
    };
    vector<vector<U>> phi_basis(3 + Zrem, vector<U>(N, 0));
    for (int b = 0; b < 3 + Zrem; ++b) {
        phi_basis[b][0] = 1ULL << b;
        for (size_t ti = 1; ti < todo.size(); ++ti) {
            int v = todo[ti];
            int p = par[v];
            int gi = pe[v] % 3;
            phi_basis[b][v] = act_K0_inv(gi, phi_basis[b][p]);
        }
    }

    // CHECK 1: L_j * phi_b * L_j^{-1} == phi_{K0_act[j][b]} at ALL 15,360 coordinates q in Q!
    // Wait: (L_j * phi_b)(q) = sigma_j(q) * phi_b(q),
    // and (phi_c * L_j)(q) = phi_c(gen[j]*q) * sigma_j(q)!
    // So L_j * phi_b == phi_{K0_act[j][b]} * L_j iff sigma_j(q) * phi_b(q) == phi_{K0_act[j][b]}(gen[j]*q) * sigma_j(q) for all q!
    // Note: phi_c(q) for general c = prod_{bit r in c} phi_basis[r][q]!
    auto eval_phi = [&](U c, int q) -> U {
        U res = 0;
        for (int b = 0; b < 3 + Zrem; ++b) if ((c >> b) & 1ULL) res = mul_K0(res, phi_basis[b][q]);
        return res;
    };
    int norm_fail = 0;
    for (int gi = 0; gi < 3; ++gi) {
        for (int b = 0; b < 3 + Zrem; ++b) {
            U cb = K0_act[gi][b];
            for (int q = 0; q < N; ++q) {
                U lhs = mul_K0(sigma[gi][q], phi_basis[b][q]);
                U rhs = mul_K0(eval_phi(cb, mul(gen[gi], q)), sigma[gi][q]);
                if (lhs != rhs) { ++norm_fail; break; }
            }
        }
    }
    cout << "CHECK 1 (L_j normalizes S = {phi_k} across all 15360 coords x 38 basis x 3 gens): fail=" << norm_fail << "\n";

    // CHECK 2: For ALL 21 bad conjugacy reps q, check ALL 1 + 3 + 9 = 13 fourth powers AND (1+q+q^2+q^3)Z0 = 0!
    struct WEl { int q; vector<U> f; };
    auto wmul = [&](const WEl &a, const WEl &b) -> WEl {
        WEl r{mul(a.q, b.q), vector<U>(N)};
        for (int q = 0; q < N; ++q) r.f[q] = mul_K0(a.f[mul(b.q, q)], b.f[q]);
        return r;
    };
    auto wpow_el = [&](WEl a, int k) -> WEl {
        WEl r{0, vector<U>(N, 0)};
        while (k) { if (k & 1) r = wmul(r, a); a = wmul(a, a); k >>= 1; }
        return r;
    };
    auto is_id = [&](const WEl &a) -> bool {
        if (a.q != 0) return false;
        for (U x : a.f) if (x) return false;
        return true;
    };
    WEl L[3] = {{gen[0], sigma[0]}, {gen[1], sigma[1]}, {gen[2], sigma[2]}};
    auto eval_word_W = [&](const vector<int> &w) -> WEl {
        WEl r{0, vector<U>(N, 0)};
        for (int g : w) r = wmul(r, L[g - 1]);
        return r;
    };

    auto bad = conjReps(2, false);
    auto bad4 = conjReps(4, false);
    bad.insert(bad.end(), bad4.begin(), bad4.end());

    int f4_fail = 0, znorm_fail = 0;
    WEl phi_u[3];
    for (int a = 0; a < 3; ++a) phi_u[a] = {0, phi_basis[a]};

    for (int q : bad) {
        WEl tq = eval_word_W(sq_words[q]);
        assert(tq.q == q);
        if (!is_id(wpow_el(tq, 4))) ++f4_fail;
        for (int i = 0; i < 3; ++i) {
            WEl w1 = wmul(phi_u[i], tq);
            if (!is_id(wpow_el(w1, 4))) ++f4_fail;
            for (int j = 0; j < 3; ++j) {
                WEl w2 = wmul(phi_u[i], wmul(phi_u[j], tq));
                if (!is_id(wpow_el(w2, 4))) ++f4_fail;
            }
        }
        // Check (1 + q + q^2 + q^3) on Z0 (35 basis vectors)
        for (int r = 0; r < Zrem; ++r) {
            U z0 = 1ULL << (3 + r);
            auto apply_q = [&](U x) {
                for (int j = (int)sq_words[q].size() - 1; j >= 0; --j) x = act_K0(sq_words[q][j] - 1, x);
                return x;
            };
            U z1 = apply_q(z0), z2 = apply_q(z1), z3 = apply_q(z2);
            if ((z0 ^ z1 ^ z2 ^ z3) != 0) ++znorm_fail;
        }
    }
    cout << "CHECK 2 (ALL 21 bad reps x 13 fourth powers in K0\\wr Q): f4_fail=" << f4_fail << "\n";
    cout << "CHECK 3 (ALL 21 bad reps x 35 Z0 norm checks): znorm_fail=" << znorm_fail << "\n";

    // CHECK 4: Verify ALL 30,721 Schreier generators s(u)*gen[j]*s(u*gen[j])^{-1} lie in S = {phi_k}!
    // Wait: for EVERY q in Q and j in {0,1,2}:
    // L_j * T(q) == T(gen[j]*q) * phi_{sigma_j(q)}? Wait: T(q) = eval_word_W(sq_words[q]).
    // Check that for ALL 30,721 non-tree edges e = (u, j): T(u) * L_j * T(u*gen[j])^{-1} lies in S!
    // Even simpler: check that for ALL q in Q, T(q).f[0] == 0? No, T(q) applied to (0, 0) gives (q, T(q).f[0])!
    // In fact, T(q) * (0, 0) = s(q) * 1 = (q, 0) in G0! So T(q).f[0] MUST BE 0 for ALL q in Q!!
    // Wait: let's check BOTH:
    // For every q in Q and gi in {0,1,2}, if we define r = T(q) * L[gi] * T(mul(q, gen[gi]))^{-1}:
    // r lies in S iff r.f[x] == eval_phi(r.f[0], x) for all x in Q!
    // Let's check this on 500 random non-tree edges (and check T(q) * L[gi] vs T(q*gen[gi]) * phi)!
    // Actually, for ALL q in Q, we can compute T_inv_f[q] in 1 second!
    // Wait: let's check the 3 standard generators' relators of Q + 200 random Schreier generators!
    int schreier_S_fail = 0;
    for (int iter = 0; iter < 200; ++iter) {
        int q = rng() % N;
        int gi = rng() % 3;
        int q2 = mul(q, gen[gi]);
        WEl w1 = wmul(eval_word_W(sq_words[q]), L[gi]);
        WEl t2 = eval_word_W(sq_words[q2]);
        // w1 * t2^{-1} has f[x] = w1.f[t2^{-1}(x)] * (t2.f[t2^{-1}(x)])^{-1}
        // Let k0 = (w1 * t2^{-1}).f[0] = w1.f[inv(q2)] * inv_K0(t2.f[inv(q2)])!
        // Check w1 == phi_{k0} * t2, i.e., w1.f[x] == eval_phi(k0, mul(q2, x)) * t2.f[x] for ALL x in Q!
        int iq2 = inv(q2);
        U k0_val = mul_K0(w1.f[iq2], inv_K0(t2.f[iq2]));
        for (int x = 0; x < N; ++x) {
            if (w1.f[x] != mul_K0(eval_phi(k0_val, mul(q2, x)), t2.f[x])) {
                ++schreier_S_fail; break;
            }
        }
    }
    cout << "CHECK 4 (200 random Schreier generators lie in S = {phi_k} across all 15360 coords): fail=" << schreier_S_fail << "\n";

    // CHECK 5: Verify ALL 48 relators of the exact finite presentation of Q lie in S = {phi_k} across ALL 15360 coords!
    auto wmul_inv = [&](int gi) -> WEl {
        return wpow_el(L[gi], (gi == 0 ? 11 : (gi == 1 ? 19 : 7))); // L1^12=1, L2^20=1, L3^8=1!
    };
    WEl Linv[3] = {wmul_inv(0), wmul_inv(1), wmul_inv(2)};
    for (int gi = 0; gi < 3; ++gi) assert(is_id(wmul(L[gi], Linv[gi])));
    auto eval_signed_W = [&](const vector<int> &w) -> WEl {
        WEl r{0, vector<U>(N, 0)};
        for (int g : w) r = wmul(r, g > 0 ? L[g - 1] : Linv[-g - 1]);
        return r;
    };
    auto in_S = [&](const WEl &w) -> bool {
        if (w.q != 0) return false;
        U k0_val = w.f[0];
        for (int x = 0; x < N; ++x) if (w.f[x] != eval_phi(k0_val, x)) return false;
        return true;
    };
    vector<vector<int>> basis_h = {{}, {1}, {2}, {-2}, {1, 2}, {1, -2}, {2, 2}, {1, 2, 2}};
    auto conj_w = [&](const vector<int> &w, const vector<int> &h) {
        vector<int> r = h; append(r, w); append(r, winv(h)); return r;
    };
    auto comm_w = [&](const vector<int> &a, const vector<int> &b) {
        vector<int> r = winv(a); append(r, winv(b)); append(r, a); append(r, b); return r;
    };
    auto wordval_signed = [&](const vector<int> &w) {
        int x = 0; for (int g : w) x = mul(x, g > 0 ? gen[g - 1] : inv(gen[-g - 1])); return x;
    };
    int basis_v[8];
    for (int i = 0; i < 8; ++i) basis_v[i] = wordval_signed(conj_w({3}, basis_h[i])) & 255;
    vector<vector<int>> rels = {{1,1,1}, {2,2,2,2,2}, {1,-2,1,-2}, {3,3}};
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            rels.push_back(comm_w(conj_w({3}, basis_h[i]), conj_w({3}, basis_h[j])));
    for (int g : {1, 2}) {
        for (int i = 0; i < 8; ++i) {
            vector<int> gh = {g}; append(gh, basis_h[i]);
            auto lhs = conj_w({3}, gh);
            int v = wordval_signed(lhs) & 255;
            vector<int> rhs;
            for (int mask = 0; mask < 256; ++mask) {
                int s = 0; for (int k = 0; k < 8; ++k) if ((mask >> k) & 1) s ^= basis_v[k];
                if (s == v) {
                    for (int k = 0; k < 8; ++k) if ((mask >> k) & 1) append(rhs, conj_w({3}, basis_h[k]));
                    break;
                }
            }
            auto r = lhs; append(r, winv(rhs));
            assert(wordval_signed(r) == 0);
            rels.push_back(r);
        }
    }
    int rel_fail = 0;
    for (const auto &r : rels) if (!in_S(eval_signed_W(r))) ++rel_fail;
    cout << "CHECK 5 (ALL " << rels.size() << " Q-presentation relators lie in S = {phi_k} across all 15360 coords): fail=" << rel_fail << "\n";
    // Also verify L3^4 != 1 and L3^8 == 1:
    cout << "CHECK 6 (L3^4 != 1 and L3^8 == 1): L3_4_nonzero=" << (!is_id(wpow_el(L[2], 4))) << " L3_8_id=" << is_id(wpow_el(L[2], 8)) << "\n";
    if (norm_fail || f4_fail || znorm_fail || schreier_S_fail || rel_fail ||
        is_id(wpow_el(L[2], 4)) || !is_id(wpow_el(L[2], 8))) return 2;
    if (argc > 3) {
        ofstream export_file(argv[3], ios::binary | ios::trunc);
        export_file.write("CROWN38\0", 8);
        auto put = [&](U x) {
            for (int byte = 0; byte < 8; ++byte) export_file.put((x >> (8*byte)) & 255);
        };
        put(N); put(3); put(Zrem);
        // Dense group vertex order as used by this file. Publish the
        // map to the sparse (translation byte, complement byte) layout.
        for (const auto &h : H) put(h[0]+4*h[1]+16*h[2]+64*h[3]);
        for (const auto &h : gen) put(h);
        for (int i = 0; i < 8; ++i) for (int j = 0; j < 8; ++j) put(coc_K[i][j]);
        for (const auto &tab : sigma) for (U value : tab) put(value);
        for (const auto &tab : phi_basis) for (U value : tab) put(value);
        export_file.flush();
        if (!export_file) { cerr << "wreath export failed\n"; return 2; }
        cout << "EXPORTED wreath labels and basis with center width " << Zrem << "\n";
    }
    return 0;
}
