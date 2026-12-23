# Breaking the $t = 1$ Barrier for Minimally Tough Chordal Graphs

[![Lean 4.37.1](https://img.shields.io/badge/Lean-v4.37.1-blue.svg)](https://lean-lang.org/)
[![Mathlib v4.37.1](https://img.shields.io/badge/Mathlib-v4.37.1-blueviolet.svg)](https://github.com/leanprover-community/mathlib4)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Proofs and Lean 4 formalization breaking the $t = 1$ barrier for the **Dallard–Fernández–Katona–Milanič–Varga Conjecture** ([arXiv:2210.00383](https://arxiv.org/abs/2210.00383), Conjecture 1.2): we expose the *all-critical leaf barrier* ($G_{13}, G_{16}$ at $t = 3/2$) showing why local single-leaf methods fail above $t = 1$, and introduce a global vertex-exchange & clique-tree rigidity framework resolving the conjecture for $1 < t \le 2$, diameter-2 chordal graphs, and radius-2 clique trees (plus $|V(G)| \ge 24$ for $2 < t \le 3$).

- **Full Paper:** **[`paper/paper.pdf`](paper/paper.pdf) (11-page AMS-style PDF)** · [`paper/paper.tex`](paper/paper.tex) (arXiv-ready LaTeX) · [`paper/paper.md`](paper/paper.md) (Markdown)
- **Zero `sorry` · Zero `native_decide` · Standard Axioms Only (`[propext, Classical.choice, Quot.sound]`)**
- **4,395 lines of Lean 4**, including full self-contained proofs of **Dirac's minimal separator theorem**, **Dirac's two non-adjacent simplicial vertices theorem**, and **Gavril's clique tree theorem** directly from the forbidden-induced-cycle definition of chordal graphs.

---

## Main Theorems Verified in Lean 4

| # | Theorem | Formal Declaration | Location |
|---|---|---|---|
| **1** | **No minimally $t$-tough chordal graph for $1 < t \le 2$** | `ChordalToughness.no_minimally_tough_chordal_le_two` | [`ChordalToughness/MainTheorems.lean`](ChordalToughness/MainTheorems.lean#L758) |
| **2** | **No minimally $t$-tough chordal graph of diameter $\le 2$ ($t > 1$)** | `ChordalToughness.no_minimally_tough_chordal_diam_le_two` | [`ChordalToughness/MainTheorems.lean`](ChordalToughness/MainTheorems.lean#L800) |
| **3** | **No minimally $t$-tough graph with clique tree diameter $\le 4$ ($t > 1$)** | `ChordalToughness.no_minimally_tough_chordal_cliqueTree_diam_le_four` | [`ChordalToughness/MainTheorems.lean`](ChordalToughness/MainTheorems.lean#L847) |
| **4** | **Every minimally $t$-tough chordal graph with $2 < t \le 3$ has $\ge 24$ vertices** | `ChordalToughness.card_ge_24_of_minimally_tough_chordal_le_three` | [`ChordalToughness/MainTheorems.lean`](ChordalToughness/MainTheorems.lean#L1208) |

### Key Structural Lemmas Also Verified

| Lemma | Statement (for minimally $t$-tough graphs with $t > 1$) | Location |
|---|---|---|
| **Isolated-$K_2$ Lemma** | In $G - S$ for a critical separator $S$ of $uv$ ($u, v \in N(s)$, $s$ simplicial), $C_u = \{u\}$ and $C_v = \{v\}$ | [`ToughnessLemmas.lean`](ChordalToughness/ToughnessLemmas.lean#L593) |
| **$W(S)$ Cardinality Bound** | $|W(S)| < t$ where $W(S) = \{w \in S : N(w) \cap (V \setminus (S \cup \{u, v\})) = \emptyset\}$ | [`ToughnessLemmas.lean`](ChordalToughness/ToughnessLemmas.lean#L1002) |
| **Outside-Neighborhood Escape** | Every $w \in S \setminus N[s]$ has a neighbor in $V \setminus (S \cup \{u, v\})$, i.e., $W(S) \subseteq N[s]$ | [`ToughnessLemmas.lean`](ChordalToughness/ToughnessLemmas.lean#L1084) |
| **Pairwise Disjoint Leaf Cliques** | Distinct leaf bags of a clique tree are pairwise disjoint: $Q_{i_1} \cap Q_{i_2} = \emptyset$ | [`MainTheorems.lean`](ChordalToughness/MainTheorems.lean#L419) |
| **Master Leaf-Child Bound** | For leaf child $r$ of penultimate node $b \sim c$: $|Q_r \cap Q_c| \ge 2$, $|Q_r \setminus Q_c| < t$, $|Q_r \cap Q_c| > t + 1$ | [`MainTheorems.lean`](ChordalToughness/MainTheorems.lean#L532) |
| **Dirac's Theorems & Gavril's Clique Tree** | Minimal separators are cliques; non-complete chordal graphs have 2 non-adjacent simplicial vertices; every connected chordal graph has a clique tree | [`Chordal.lean`](ChordalToughness/Chordal.lean#L191) |

The definitions in [`ChordalToughness/Defs.lean`](ChordalToughness/Defs.lean) (`IsChordal`, `numComponents`, `IsTough`, `HasToughness`, `IsMinimallyTough`) match verbatim those of `FormalConjectures/Arxiv/2603.05100/MinimallyToughChordal.lean`.

---

## Sharpness Witnesses ($G_{13}$ and $G_{16}$)

Why do local single-leaf arguments (which resolve $\frac{1}{2} < t \le 1$) fail for $t > 1$?

[`scripts/verify_theorems.cpp`](scripts/verify_theorems.cpp) constructs and verifies by exact subset enumeration:
- **$G_{13}$ ($n = 13$, $t = 3/2$):** A chordal graph where **all 6 edges** of a leaf maximal clique $Q_0 \cong K_4$ (including all 3 edges of its minimal separator) are critical ($18/36$ edges non-critical overall).
- **$G_{16}$ ($n = 16$, $t = 3/2$):** A chordal graph with **4 pairwise disjoint leaf maximal cliques** where **all 6 edges** of $Q_0$ remain critical ($21/45$ edges non-critical overall).
- **1,000 random chordal graphs with $t > 1$:** 0 minimally tough graphs found, 0 violations of any structural lemma.

---

## Building & Verifying Locally

### Prerequisites
- [elan](https://github.com/leanprover/elan) (automatically selects Lean `v4.37.1` from [`lean-toolchain`](lean-toolchain))
- `g++` (C++17) for the optional witness verification script

### Commands

```bash
# 1. Download precompiled Mathlib oleans (recommended)
lake exe cache get

# 2. Build the entire Lean 4 formalization
lake build

# 3. Verify zero sorry / axiom / native_decide
rg "\b(sorry|axiom|native_decide|admit|unsafe)\b" ChordalToughness ChordalToughness.lean

# 4. Audit axioms of all main and foundational theorems
lake env lean scripts/check_axioms.lean

# 5. Compile and run the C++ sharpness witness & stress-test verifier
g++ -O2 -std=c++17 scripts/verify_theorems.cpp -o verify_theorems
./verify_theorems
```

Expected output of `lake env lean scripts/check_axioms.lean`:

```text
'ChordalToughness.no_minimally_tough_chordal_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalToughness.no_minimally_tough_chordal_diam_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalToughness.no_minimally_tough_chordal_cliqueTree_diam_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChordalToughness.card_ge_24_of_minimally_tough_chordal_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Repository Layout

```text
.
├── ChordalToughness.lean                  # Root library import
├── ChordalToughness/
│   ├── Defs.lean                          # Definitions matching FormalConjectures
│   ├── ToughnessLemmas.lean               # Isolated-K_2, |W(S)| < t, Escape, Obstruction
│   ├── Chordal.lean                       # Dirac's theorems & Gavril's clique tree theorem
│   └── MainTheorems.lean                  # Disjoint leaves, Master Bound, Theorems 1–4
├── paper/
│   ├── paper.pdf                          # Compiled 11-page AMS-style PDF
│   ├── paper.tex                          # Publication-grade arXiv-ready LaTeX manuscript
│   └── paper.md                           # GitHub-readable Markdown paper
├── scripts/
│   ├── check_axioms.lean                  # Lean 4 axiom audit script
│   └── verify_theorems.cpp                # C++ verifier for G_13, G_16 & random stress tests
├── .github/workflows/lean.yml             # CI: lake build + sorry check + axiom audit + C++
├── lakefile.toml / lake-manifest.json / lean-toolchain
├── CITATION.cff
└── LICENSE
```

---

## Verification

All definitions and theorems are formally verified in **Lean 4.37.1** with **Mathlib v4.37.1** (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), and the sharpness constructions $G_{13}$ and $G_{16}$ are independently verified by [`scripts/verify_theorems.cpp`](scripts/verify_theorems.cpp).

## Citation

If you use this formalization or paper, please cite using [`CITATION.cff`](CITATION.cff) or:

```bibtex
@misc{zjjyyds2026minimallytoughchordal,
  author       = {zjjyyds},
  title        = {On Minimally $t$-Tough Chordal Graphs: Resolution for $1 < t \le 2$, Diameter-2 Graphs, and Radius-2 Clique Trees},
  year         = {2026},
  howpublished = {\url{https://github.com/zjjyyds/minimally-tough-chordal-lean4}},
  note         = {Lean 4.37.1 / Mathlib v4.37.1 formalization and manuscript}
}
```
