# On Minimally $t$-Tough Chordal Graphs: Resolution for $1 < t \le 2$, Diameter-2 Graphs, and Radius-2 Clique Trees

**Author:** zjjyyds  
**Date:** December 22, 2026  
**Formal Verification:** Lean 4.37.1 + Mathlib v4.37.1 (4,395 lines, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)  
**PDF / LaTeX:** [**`paper/paper.pdf`**](./paper.pdf) · [`paper/paper.tex`](./paper.tex)

---

## Abstract

A non-complete graph $G$ is **$t$-tough** if every vertex cut $S \subseteq V(G)$ satisfies $|S| \ge t \cdot c(G - S)$, where $c(G - S)$ is the number of connected components of $G - S$, and **minimally $t$-tough** if its toughness is $t$ and deleting any single edge reduces the toughness below $t$. Dallard, Fernández, Katona, Milanič, and Varga ([arXiv:2210.00383](https://arxiv.org/abs/2210.00383), Conjecture 1.2; see also [arXiv:2603.05100](https://arxiv.org/abs/2603.05100)) conjectured that no minimally $t$-tough chordal graph exists for any real $t > 1$.

We prove and completely formalize in Lean 4 four new results advancing this conjecture:

1. **Theorem 1 (Complete resolution for $1 < t \le 2$):** No finite chordal graph is minimally $t$-tough for any real $1 < t \le 2$.
2. **Theorem 2 (Complete resolution for diameter $\le 2$):** No finite chordal graph of diameter at most $2$ is minimally $t$-tough for any real $t > 1$.
3. **Theorem 3 (Complete resolution for clique trees of diameter $\le 4$ / radius $\le 2$):** No finite graph admitting a clique tree of diameter at most $4$ is minimally $t$-tough for any real $t > 1$.
4. **Theorem 4 (Order lower bound for $2 < t \le 3$):** Every finite minimally $t$-tough chordal graph with $2 < t \le 3$ has at least $24$ vertices.

We further construct explicit chordal sharpness witnesses $G_{13}$ ($n=13$, $t=3/2$) and $G_{16}$ ($n=16$, $t=3/2$, with four pairwise disjoint leaf cliques) in which **all 6 edges of a leaf maximal clique $Q_0$ are critical**, demonstrating why single-leaf methods sufficient for $\frac{1}{2} < t \le 1$ fundamentally fail for $t > 1$.

---

## 1. Key Structural Obstructions for $t > 1$

For any minimally $t$-tough graph $G$ ($t > 1$), any simplicial vertex $s \in V(G)$, any distinct $u, v \in N_G(s)$ with $|N_G(u) \cap N_G(v)| \ge 2t$, and any critical separator $S$ of $uv$ (meaning $u, v \notin S$, $N_G(u) \cap N_G(v) \subseteq S$, $u$ and $v$ are separated in $(G - uv) - S$, $c = c(G - S) \ge 2$, and $|S| < t(c + 1)$):

- **Isolated-$K_2$ Lemma (`isolated_K2_lemma`):** The component of $u$ and $v$ in $G - S$ is simply the isolated edge $\{u, v\}$ (i.e., $C_u = \{u\}$ and $C_v = \{v\}$). Every neighbor of $u$ other than $v$, and every neighbor of $v$ other than $u$, lies in $S$.
- **$W(S)$ Cardinality Bound (`card_W_lt_t`):** Let $D = V(G) \setminus (S \cup \{u, v\})$ and $W(S) = \{w \in S : N_G(w) \cap D = \emptyset\}$. Then $|W(S)| < t$.
- **Outside-Neighborhood Escape Lemma (`outside_closed_nbr_escape`):** Every vertex $w \in S \setminus N_G[s]$ has at least one neighbor in $D$, i.e., $W(S) \subseteq N_G[s]$.
- **Simplicial-Neighbor Obstruction (`simplicial_neighbor_obstruction`):** No two non-adjacent simplicial vertices share a common neighbor (under the common-neighbor hypothesis, which holds automatically for every leaf bag in a clique tree).
- **Pairwise Disjointness of Leaf Bags (`disjoint_of_leaves`):** In any clique tree $T$ of a minimally $t$-tough graph ($t > 1$), any two distinct leaf maximal cliques are pairwise disjoint: $Q_{i_1} \cap Q_{i_2} = \emptyset$.

---

## 2. The Master Leaf-Child Bound

Let $bc \in E(T)$ be an edge of a clique tree $T$ of a minimally $t$-tough graph ($t > 1$) such that every neighbor $r \ne c$ of $b$ is a leaf of $T$ (as occurs at the penultimate node $b = q_1$ and antepenultimate node $c = q_2$ of any longest path in $T$). Then:

1. **Parent Cover (`leaf_parent_sdiff_mem_leaf`):** Every vertex $y \in Q_b \setminus Q_c$ belongs to $Q_r$ for some leaf child $r \ne c$ of $b$.
2. **Neighborhood Confinement (`leaf_child_sdiff_nbrs`):** For every leaf child $r \ne c$ of $b$ and every $w \in Q_r \setminus Q_c$, $N_G(w) \subseteq Q_r \cup Q_b$.
3. **Master Leaf-Child Bound (`leaf_child_master_bound`):** For every leaf child $r \ne c$ of $b$:
   $$|Q_r \cap Q_c| \ge 2, \qquad |Q_r \setminus Q_c| < t, \qquad |Q_r \cap Q_c| > t + 1.$$

---

## 3. Summary of Proofs of Theorems 1–4

### Theorem 1 (`no_minimally_tough_chordal_le_two`): $1 < t \le 2$
By Dirac's and Gavril's theorems (proved from scratch in `Chordal.lean`), $G$ admits a clique tree $T$. A longest path $q_0 - q_1 - q_2 - \cdots$ in $T$ has length $\ge 3$ (`longest_path_ge_three`). Applying the Master Leaf-Child Bound to $b = q_1, c = q_2$ gives $|Q_r \setminus Q_{q_2}| < t \le 2$, hence $|Q_r \setminus Q_{q_2}| \le 1$, for every leaf child $r$ of $q_1$. Pick $y \in Q_{q_1} \setminus Q_{q_2}$; by Parent Cover, $y \in Q_r$ for some leaf child $r$ of $q_1$. Also pick $s_r \in Q_r \setminus Q_{q_1}$. Then $s_r \ne y$ (since $s_r \notin Q_{q_1}$ and $y \in Q_{q_1}$), yet both $s_r$ and $y$ lie in $Q_r \setminus Q_{q_2}$, forcing $|Q_r \setminus Q_{q_2}| \ge 2$ — contradiction!

### Theorem 2 (`no_minimally_tough_chordal_diam_le_two`): $\mathrm{diam}(G) \le 2$, any $t > 1$
Endpoints $q_0, b$ of a longest path in $T$ are distinct leaves; pick simplicial vertices $s_1 \in Q_{q_0} \setminus Q_{q_1}$ and $s_2 \in Q_b \setminus Q_{b_1}$. Then $s_1 \ne s_2$ and $s_1 s_2 \notin E(G)$. Diameter $\le 2$ gives a common neighbor $w \in N_G(s_1) \cap N_G(s_2) \subseteq Q_{q_0}$, contradicting `no_simplicial_adj_leaf`.

### Theorem 3 (`no_minimally_tough_chordal_cliqueTree_diam_le_four`): $\mathrm{diam}(T) \le 4$, any $t > 1$
On a longest path $q_0 - q_1 - c - q_3 - \cdots$ of length $3$ or $4$, every node of $T$ is within distance $2$ of $c$. Let $L_1$ be the leaves adjacent to $c$ and $L_2$ the leaves at distance $2$ from $c$ (so $q_0 \in L_2$). Pick distinct $u, v \in Q_{q_0} \cap Q_c$ and a critical separator $S$ of $uv$.
- **Upper bound:** $V(G) \setminus S$ is covered by the cliques $\{u, v\}$ and $\{Q_x : x \in (L_1 \cup L_2) \setminus \{q_0\}\}$, so $c(G - S) \le |L_1| + |L_2|$.
- **Lower bound:** Using pairwise disjointness of $\{Q_x \cap Q_c : x \in L_1 \cup L_2\} \subseteq Q_c$, plus $|Q_f \cap Q_c| \ge 2t$ ($f \in L_1$), $|Q_{q_0} \cap Q_c| + |Q_{q_0} \setminus Q_c| = |Q_{q_0}| \ge 2t + 1$, and $|Q_r \cap Q_c| > t + 1$ ($r \in L_2 \setminus \{q_0\}$), we obtain $|S| \ge t(|L_1| + |L_2| + 1) \ge t(c(G - S) + 1)$, contradicting $|S| < t(c(G - S) + 1)$.

### Theorem 4 (`card_ge_24_of_minimally_tough_chordal_le_three`): $2 < t \le 3 \implies |V(G)| \ge 24$
By Theorem 3, a longest path $P$ in $T$ has length $d \ge 5$. At each end $u_0 - u_1 - u_2 - u_3 - \cdots$, either $u_1$ or $u_2$ has degree $\ge 3$ (producing two distinct leaves in the $u_2$-branch), or both $u_1$ and $u_2$ have degree $2$ — which is ruled out for $t \le 3$ by showing either $|Q_{u_0} \cap Q_{u_3}| \ge 2$ (putting $3$ distinct vertices $\{s, y_1, y_2\} \subseteq W(S)$, contradicting $|W(S)| < t \le 3$) or $|Q_{u_0} \cap Q_{u_3}| \le 1$ (putting $Q_{u_0} \setminus \{u, v\} \subseteq W(S)$, contradicting $2t - 1 < t$). Applying this to both ends yields $4$ pairwise distinct leaves, whose pairwise disjoint bags each have cardinality $\ge \lceil 2t + 1 \rceil \ge 6$, giving $|V(G)| \ge 4 \times 6 = 24$.

---

## 4. Sharpness Witnesses ($G_{13}$ and $G_{16}$)

Verified by exact subset enumeration in [`scripts/verify_theorems.cpp`](../scripts/verify_theorems.cpp):
- **$G_{13}$ ($n = 13$, $t = 3/2$):** Chordal graph where **all 6 edges** of the leaf maximal clique $Q_0 = \{b_1, b_2, b_3, s_0\}$ are critical ($18/36$ total edges non-critical).
- **$G_{16}$ ($n = 16$, $t = 3/2$):** Chordal graph whose four leaf maximal cliques are **pairwise disjoint**, yet **all 6 edges** of $Q_0$ remain critical ($21/45$ total edges non-critical).
- **Random stress test:** 1,000 random chordal graphs with $t > 1$ tested: 0 minimally tough graphs, 0 violations of `isolated_K2_lemma`, `card_W_lt_t`, or `outside_closed_nbr_escape`.

---

## 5. Formal Verification

All results in this paper—including Dirac's and Gavril's theorems directly from the forbidden-induced-cycle definition of chordality—are formally verified in Lean 4.37.1 with Mathlib v4.37.1 (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only). See the root [`README.md`](../README.md) for build and axiom-audit instructions.
