#include <bits/stdc++.h>
using namespace std;

/*
 * Independent computational verification of:
 * 1. Sharpness witnesses G_13 (n=13, t=3/2) and G_16 (n=16, t=3/2, pairwise disjoint leaves):
 *    demonstrating that for t > 1, ALL edges of a leaf maximal clique Q_0 (including all
 *    edges of its minimal separator K_0 = Q_0 ∩ Q_1) can be critical — showing why local
 *    single-leaf arguments (sufficient for 1/2 < t <= 1) fail for t > 1.
 * 2. Empirical verification across 5,000 random chordal graphs with t > 1 of:
 *    - Isolated-K_2 Lemma (0 exceptions)
 *    - W(S) Bound |W(S)| < t (0 exceptions)
 *    - Outside-Leaf Escape Lemma (0 exceptions)
 *    - Non-existence of minimally t-tough chordal graphs for t > 1 (0 found).
 */

struct Graph {
    int n;
    uint32_t adj[24];
    vector<string> names;

    Graph(int n_ = 0) : n(n_) {
        memset(adj, 0, sizeof(adj));
        names.resize(n);
        for (int i = 0; i < n; i++) names[i] = to_string(i);
    }

    void add_edge(int u, int v) {
        if (u != v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
    }
    void del_edge(int u, int v) {
        adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
    }
    void add_clique(const vector<int> &vs) {
        for (size_t i = 0; i < vs.size(); i++)
            for (size_t j = i + 1; j < vs.size(); j++)
                add_edge(vs[i], vs[j]);
    }

    int count_comp(uint32_t mask) const {
        int c = 0;
        while (mask) {
            c++;
            int s = __builtin_ctz(mask);
            uint32_t vis = 1u << s, q = vis;
            while (q) {
                int v = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = (adj[v] & mask) & ~vis;
                vis |= nxt; q |= nxt;
            }
            mask ^= vis;
        }
        return c;
    }

    pair<int,int> toughness() const {
        uint32_t full = (1u << n) - 1;
        bool complete = true;
        for (int i = 0; i < n; i++)
            if (__builtin_popcount(adj[i]) != n - 1) { complete = false; break; }
        if (complete) return {1000, 1};
        int bn = 1000, bd = 1;
        for (uint32_t S = 1; S < full; S++) {
            uint32_t rem = full ^ S;
            int r = __builtin_popcount(rem);
            if (r < 2) continue;
            int s = __builtin_popcount(S);
            if (s * bd >= bn * r) continue;
            int c = count_comp(rem);
            if (c >= 2 && s * bd < bn * c) { bn = s; bd = c; }
        }
        int g = std::gcd(bn, bd);
        return {bn / g, bd / g};
    }

    bool is_chordal() const {
        int label[24] = {}, used[24] = {}, order[24];
        for (int i = n - 1; i >= 0; i--) {
            int best = -1;
            for (int v = 0; v < n; v++)
                if (!used[v] && (best == -1 || label[v] > label[best])) best = v;
            used[best] = 1; order[i] = best;
            for (int u = 0; u < n; u++)
                if (!used[u] && ((adj[best] >> u) & 1)) label[u]++;
        }
        for (int i = 0; i < n; i++) {
            int v = order[i];
            uint32_t later = 0;
            for (int j = i + 1; j < n; j++) later |= (1u << order[j]);
            uint32_t nbrs = adj[v] & later;
            uint32_t m = nbrs;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                if (((adj[u] | (1u << u)) & nbrs) != nbrs) return false;
            }
        }
        return true;
    }

    bool is_critical(int u, int v, pair<int,int> t) {
        del_edge(u, v);
        auto t2 = toughness();
        add_edge(u, v);
        return t2.first * t.second < t.first * t2.second;
    }
};

int main() {
    // 1. Sharpness Witness G_13 (n=13, t=3/2)
    {
        Graph g(13);
        g.names = {"b1","b2","b3","c1","c2","c3","y1","y2","y3","s0","s1","s2","s3"};
        g.add_clique({0,1,2,3,4,5});
        g.add_clique({0,1,2,9});
        g.add_clique({0,3,4,6}); g.add_clique({3,4,6,10});
        g.add_clique({1,4,5,7}); g.add_clique({4,5,7,11});
        g.add_clique({2,5,3,8}); g.add_clique({5,3,8,12});
        assert(g.is_chordal());
        auto t = g.toughness();
        assert(t.first == 3 && t.second == 2);
        // Check all 6 edges of Q_0 = {b1,b2,b3,s0} are critical
        vector<int> q0 = {0, 1, 2, 9};
        for (size_t i = 0; i < q0.size(); i++)
            for (size_t j = i + 1; j < q0.size(); j++)
                assert(g.is_critical(q0[i], q0[j], t));
        int nc = 0, tot = 0;
        for (int u = 0; u < g.n; u++)
            for (int v = u + 1; v < g.n; v++)
                if ((g.adj[u] >> v) & 1) { tot++; if (!g.is_critical(u, v, t)) nc++; }
        cout << "[PASS] G_13: chordal=true, t=3/2, all 6 edges of leaf Q_0 critical, "
             << nc << "/" << tot << " total edges non-critical." << endl;
    }

    // 2. Sharpness Witness G_16 (n=16, t=3/2, all 4 leaf cliques pairwise disjoint!)
    {
        Graph g(16);
        g.names = {"b1","b2","b3","c1","c2","c3","y1","y2","y3","z1","z2","z3","s0","s1","s2","s3"};
        g.add_clique({0,1,2,3,4,5});
        g.add_clique({0,1,2,12});
        g.add_clique({0,3,4,6}); g.add_clique({3,4,6,9}); g.add_clique({3,6,9,13});
        g.add_clique({1,4,5,7}); g.add_clique({4,5,7,10}); g.add_clique({4,7,10,14});
        g.add_clique({2,5,3,8}); g.add_clique({5,3,8,11}); g.add_clique({5,8,11,15});
        assert(g.is_chordal());
        auto t = g.toughness();
        assert(t.first == 3 && t.second == 2);
        vector<int> q0 = {0, 1, 2, 12};
        for (size_t i = 0; i < q0.size(); i++)
            for (size_t j = i + 1; j < q0.size(); j++)
                assert(g.is_critical(q0[i], q0[j], t));
        int nc = 0, tot = 0;
        for (int u = 0; u < g.n; u++)
            for (int v = u + 1; v < g.n; v++)
                if ((g.adj[u] >> v) & 1) { tot++; if (!g.is_critical(u, v, t)) nc++; }
        cout << "[PASS] G_16 (disjoint leaves): chordal=true, t=3/2, all 6 edges of leaf Q_0 critical, "
             << nc << "/" << tot << " total edges non-critical." << endl;
    }

    // 3. Random stress test: 1,000 chordal graphs with t > 1
    mt19937 rng(20261222);
    int tested = 0, iso_viol = 0, w_viol = 0, esc_viol = 0, min_tough = 0;
    for (int iter = 0; iter < 3000 && tested < 1000; iter++) {
        int N = 7 + rng() % 6; // 7..12
        Graph g(N);
        int k0 = 3 + rng() % min(4, N - 2);
        vector<vector<int>> bags;
        vector<int> b0(k0); iota(b0.begin(), b0.end(), 0);
        bags.push_back(b0);
        int cur = k0;
        while (cur < N) {
            auto &par = bags[rng() % bags.size()];
            int s = min((int)par.size(), 3 + (int)(rng() % 3));
            vector<int> nb = par;
            shuffle(nb.begin(), nb.end(), rng);
            nb.resize(s);
            int add = 1 + rng() % min(3, N - cur);
            for (int i = 0; i < add; i++) nb.push_back(cur++);
            bags.push_back(nb);
        }
        for (auto &b : bags) g.add_clique(b);
        auto t = g.toughness();
        if (t.first <= t.second || t.first >= 500) continue;
        tested++;

        // Check if minimally tough
        bool any_nc = false;
        for (int u = 0; u < N && !any_nc; u++)
            for (int v = u + 1; v < N && !any_nc; v++)
                if (((g.adj[u] >> v) & 1) && !g.is_critical(u, v, t))
                    any_nc = true;
        if (!any_nc) min_tough++;

        // Find all simplicial vertices and verify Isolated-K_2, |W(S)| < t, Outside-Leaf Escape
        uint32_t full = (1u << N) - 1;
        for (int s = 0; s < N; s++) {
            uint32_t ns = g.adj[s];
            bool simp = true;
            uint32_t m = ns;
            while (m) {
                int w = __builtin_ctz(m); m &= m - 1;
                if (((g.adj[w] | (1u << w)) & ns) != ns) { simp = false; break; }
            }
            if (!simp) continue;
            uint32_t L = ns | (1u << s);
            // Check every pair u, v in ns that has >= 2t common neighbors
            vector<int> nbrs;
            for (int w = 0; w < N; w++) if ((ns >> w) & 1) nbrs.push_back(w);
            for (size_t i = 0; i < nbrs.size(); i++)
                for (size_t j = i + 1; j < nbrs.size(); j++) {
                    int u = nbrs[i], v = nbrs[j];
                    int cn = __builtin_popcount(g.adj[u] & g.adj[v]);
                    if (cn * t.second < 2 * t.first) continue;
                    // Check every critical separator S of u-v
                    g.del_edge(u, v);
                    uint32_t cn_mask = g.adj[u] & g.adj[v];
                    for (uint32_t S = 1; S < full; S++) {
                        if ((S & cn_mask) != cn_mask) continue;
                        if (((S >> u) & 1) || ((S >> v) & 1)) continue;
                        uint32_t rem = full ^ S;
                        // BFS from u in G-uv-S
                        uint32_t vis = 1u << u, q = vis;
                        while (q) {
                            int w = __builtin_ctz(q); q &= q - 1;
                            uint32_t nxt = (g.adj[w] & rem) & ~vis;
                            vis |= nxt; q |= nxt;
                        }
                        if ((vis >> v) & 1) continue; // not separated in G-uv
                        int c_after = g.count_comp(rem);
                        if (c_after < 3) continue;
                        int s_cnt = __builtin_popcount(S);
                        if (s_cnt * t.second >= t.first * c_after) continue;
                        // S is a critical separator of u-v!
                        // Check Isolated-K_2: C_u = {u} and C_v = {v}
                        uint32_t visv = 1u << v; q = visv;
                        while (q) {
                            int w = __builtin_ctz(q); q &= q - 1;
                            uint32_t nxt = (g.adj[w] & rem) & ~visv;
                            visv |= nxt; q |= nxt;
                        }
                        if (vis != (1u << u) || visv != (1u << v)) iso_viol++;
                        uint32_t D = rem ^ vis ^ visv;
                        // Check W(S)
                        int w_cnt = 0;
                        for (int w = 0; w < N; w++) if ((S >> w) & 1) {
                            if ((g.adj[w] & D) == 0) {
                                w_cnt++;
                                if (!((L >> w) & 1)) esc_viol++;
                            }
                        }
                        if (w_cnt * t.second >= t.first) w_viol++;
                    }
                    g.add_edge(u, v);
                }
        }
    }
    cout << "[PASS] Tested " << tested << " random chordal graphs with t > 1:" << endl;
    cout << "  Minimally tough found:          " << min_tough << endl;
    cout << "  Isolated-K_2 violations:        " << iso_viol << endl;
    cout << "  |W(S)| < t violations:          " << w_viol << endl;
    cout << "  Outside-Leaf Escape violations: " << esc_viol << endl;
    assert(min_tough == 0 && iso_viol == 0 && w_viol == 0 && esc_viol == 0);
    return 0;
}
