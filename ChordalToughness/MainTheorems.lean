import ChordalToughness.Chordal

/-!
# Main Theorems on Minimally $t$-Tough Chordal Graphs ($t > 1$)

This file establishes our four main theorems toward the
Dallard–Fernández–Katona–Milanič–Varga conjecture (`arXiv:2210.00383`, Conj. 1.2;
`arXiv:2603.05100`; `FormalConjectures/Arxiv/2603.05100/MinimallyToughChordal.lean`):

1. **Theorem 1 (`no_minimally_tough_chordal_le_two`)**:
   No finite chordal graph is minimally $t$-tough for any $1 < t \le 2$.
   (Combined with Katona–Varga's $1/2 < t \le 1$ theorem, this doubles the resolved
   toughness range for general chordal graphs from $(1/2, 1]$ to $(1/2, 2]$.)
2. **Theorem 2 (`no_minimally_tough_chordal_diam_le_two`)**:
   No finite chordal graph of diameter $\le 2$ is minimally $t$-tough for any $t > 1$.
   (Strictly generalizes the universal-vertex theorem of Dallard et al.)
3. **Theorem 3 (`no_minimally_tough_chordal_cliqueTree_diam_le_four`)**:
   No finite chordal graph admitting a clique tree of diameter $\le 4$ (equivalently
   radius $\le 2$) is minimally $t$-tough for any $t > 1$.
   (Strictly generalizes the split-graph / clique-tree-diameter-$\le 2$ theorem.)
4. **Theorem 4 (`card_ge_24_of_minimally_tough_chordal_le_three`)**:
   Any finite minimally $t$-tough chordal graph with $2 < t \le 3$ has clique-tree
   diameter $\ge 5$, at least $4$ pairwise disjoint leaf maximal cliques of size $\ge 6$,
   and therefore at least $24$ vertices.
-/

namespace ChordalToughness

open SimpleGraph Set

/-! ## Section 1: Finite Tree Path Helpers -/

section TreeHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma path_length_le_card {T : SimpleGraph ι} {a b : ι} (p : T.Walk a b) (hp : p.IsPath) :
    p.length ≤ Fintype.card ι := by
  have h1 : p.support.length ≤ Fintype.card ι := hp.support_nodup.length_le_card
  have h2 : p.support.length = p.length + 1 := p.length_support
  omega

/-- Every nonempty finite tree has a simple path of maximum length. -/
lemma exists_longest_path {T : SimpleGraph ι} (hT : T.IsTree) :
    ∃ (a b : ι) (p : T.Walk a b), p.IsPath ∧
      ∀ (x y : ι) (q : T.Walk x y), q.IsPath → q.length ≤ p.length := by
  classical
  have hne : Nonempty ι := hT.1.nonempty
  obtain ⟨v₀⟩ := hne
  have hex : ∃ m : ℕ, ∃ (a b : ι) (p : T.Walk a b), p.IsPath ∧ Fintype.card ι - p.length = m :=
    ⟨Fintype.card ι, v₀, v₀, .nil, Walk.IsPath.nil, by simp⟩
  let m := Nat.find hex
  obtain ⟨a, b, p, hp, hpm⟩ := Nat.find_spec hex
  refine ⟨a, b, p, hp, fun x y q hq => ?_⟩
  have hle_p : p.length ≤ Fintype.card ι := path_length_le_card p hp
  have hle_q : q.length ≤ Fintype.card ι := path_length_le_card q hq
  have hmin : m ≤ Fintype.card ι - q.length := Nat.find_min' hex ⟨x, y, q, hq, rfl⟩
  dsimp only [m] at hmin
  omega

/-- In an acyclic graph, prepending an edge `T.Adj r a` to a path `p : T.Walk a b` where `r` is
not the second vertex of `p` (or `p` is nil) yields a valid simple path! -/
lemma isPath_cons_of_ne_snd {T : SimpleGraph ι} (hT : T.IsAcyclic)
    {r a b : ι} (hra : T.Adj r a) {p : T.Walk a b} (hp : p.IsPath)
    (hnot : r ∉ p.support) :
    (Walk.cons hra p).IsPath := by
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  exact ⟨hnot, hp.support_nodup⟩

lemma notMem_support_of_adj_ne_snd {T : SimpleGraph ι} (hT : T.IsAcyclic)
    {r a b : ι} (hra : T.Adj r a) {p : T.Walk a b} (hp : p.IsPath)
    (hne : ∀ (c : ι) (hac : T.Adj a c) (p' : T.Walk c b), p = .cons hac p' → r ≠ c) :
    r ∉ p.support := by
  intro hmem
  have hsnd := hT.eq_snd_of_adj_start hp hra.symm hmem
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact hra.ne hmem
  | @cons _ c _ hac p' =>
    exact hne c hac p' rfl (by simpa using hsnd)

/-- If `p = .cons h01 p'` is a longest simple path in a tree `T`, then its starting vertex `q₀`
is a leaf with unique neighbor `q₁`. -/
lemma longest_path_start_isLeaf {T : SimpleGraph ι} (hT : T.IsTree)
    {q₀ q₁ b : ι} (h01 : T.Adj q₀ q₁) (p' : T.Walk q₁ b)
    (hp : (Walk.cons h01 p').IsPath)
    (hmax : ∀ (x y : ι) (q : T.Walk x y), q.IsPath → q.length ≤ (Walk.cons h01 p').length) :
    ∀ r, T.Adj q₀ r → r = q₁ := by
  intro r h0r
  by_contra hrne
  have hr_not : r ∉ (Walk.cons h01 p').support :=
    notMem_support_of_adj_ne_snd hT.isAcyclic h0r.symm hp (fun c _ _ heq => by
      cases heq; exact hrne)
  have hlong := isPath_cons_of_ne_snd hT.isAcyclic h0r.symm hp hr_not
  have hle := hmax r b (.cons h0r.symm (.cons h01 p')) hlong
  simp only [Walk.length_cons] at hle
  omega

/-- If `p = .cons h01 (.cons h12 p'')` is a longest simple path in a tree `T`, then every
neighbor `r ≠ q₂` of `q₁` is a leaf with unique neighbor `q₁`. -/
lemma longest_path_penultimate_nbr_isLeaf {T : SimpleGraph ι} (hT : T.IsTree)
    {q₀ q₁ q₂ b : ι} (h01 : T.Adj q₀ q₁) (h12 : T.Adj q₁ q₂) (p'' : T.Walk q₂ b)
    (hp : (Walk.cons h01 (.cons h12 p'')).IsPath)
    (hmax : ∀ (x y : ι) (q : T.Walk x y), q.IsPath →
      q.length ≤ (Walk.cons h01 (.cons h12 p'')).length)
    {r : ι} (h1r : T.Adj q₁ r) (hr2 : r ≠ q₂) :
    ∀ s, T.Adj r s → s = q₁ := by
  intro s hrs
  by_contra hsne
  have hp1 : (Walk.cons h12 p'').IsPath := hp.of_cons
  have hr_not : r ∉ (Walk.cons h12 p'').support :=
    notMem_support_of_adj_ne_snd hT.isAcyclic h1r.symm hp1 (fun c _ _ heq => by
      cases heq; exact hr2)
  have hp2 : (Walk.cons h1r.symm (.cons h12 p'')).IsPath :=
    isPath_cons_of_ne_snd hT.isAcyclic h1r.symm hp1 hr_not
  have hs_not : s ∉ (Walk.cons h1r.symm (.cons h12 p'')).support :=
    notMem_support_of_adj_ne_snd hT.isAcyclic hrs.symm hp2 (fun c _ _ heq => by
      cases heq; exact hsne)
  have hp3 : (Walk.cons hrs.symm (.cons h1r.symm (.cons h12 p''))).IsPath :=
    isPath_cons_of_ne_snd hT.isAcyclic hrs.symm hp2 hs_not
  have hle := hmax s b _ hp3
  simp only [Walk.length_cons] at hle
  omega

/-- In a finite tree `T`, for any edge `T.Adj u v`, there exists a leaf `l` (with some unique
neighbor `p`) whose unique path from `u` starts with `u - v` (in particular `u` is not on the
path from `v` to `l`, and `l ≠ u`). -/
lemma exists_leaf_in_subtree {T : SimpleGraph ι} (hT : T.IsTree) {u v : ι} (huv : T.Adj u v) :
    ∃ (l p : ι), T.Adj l p ∧ (∀ k, T.Adj l k → k = p) ∧
      ∃ q : T.Walk u l, q.IsPath ∧ v ∈ q.support ∧ l ≠ u := by
  classical
  have hex : ∃ m : ℕ, ∃ (l : ι) (q' : T.Walk v l),
      (Walk.cons huv q').IsPath ∧ Fintype.card ι - (Walk.cons huv q').length = m :=
    ⟨Fintype.card ι - 1, v, .nil,
      by rw [Walk.isPath_def]; simp [huv.ne], by simp⟩
  let m := Nat.find hex
  obtain ⟨l, q', hq, hqm⟩ := Nat.find_spec hex
  have hne_lu : l ≠ u := by
    rintro rfl
    have hnd := hq.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (Walk.end_mem_support q')
  have hrev := hq.reverse
  cases hpr : (Walk.cons huv q').reverse with
  | nil =>
    have hlen := congrArg Walk.length hpr
    simp at hlen
  | @cons _ p _ hlp r' =>
    rw [hpr] at hrev
    refine ⟨l, p, hlp, ?_, Walk.cons huv q', hq, by simp [Walk.support_cons], hne_lu⟩
    intro k hlk
    by_contra hkp
    have hk_not : k ∉ (Walk.cons hlp r').support :=
      notMem_support_of_adj_ne_snd hT.isAcyclic hlk.symm hrev (fun c _ _ heq => by
        cases heq; exact hkp)
    have hlong := (isPath_cons_of_ne_snd hT.isAcyclic hlk.symm hrev hk_not).reverse
    have hstart : (Walk.cons hlk.symm (Walk.cons hlp r')).reverse =
        (Walk.cons huv q').concat hlk := by
      rw [Walk.reverse_cons, ← hpr, Walk.reverse_reverse, Walk.concat_eq_append]
    rw [hstart] at hlong
    have hcons_eq : (Walk.cons huv q').concat hlk = Walk.cons huv (q'.concat hlk) := rfl
    rw [hcons_eq] at hlong
    have hle1 : (Walk.cons huv (q'.concat hlk)).length ≤ Fintype.card ι :=
      path_length_le_card _ hlong
    have hlt_m : Fintype.card ι - (Walk.cons huv (q'.concat hlk)).length < m := by
      dsimp only [m]
      rw [← hqm]
      simp only [Walk.length_cons, Walk.length_concat] at hle1 ⊢
      omega
    exact Nat.find_min hex hlt_m ⟨k, q'.concat hlk, hlong, rfl⟩

lemma leaf_nbr_mem_path {T : SimpleGraph ι} (hT : T.IsTree) {i j k : ι}
    (hij : T.Adj i j) (hleaf : ∀ r, T.Adj i r → r = j) (hki : k ≠ i)
    {p : T.Walk i k} (hp : p.IsPath) : j ∈ p.support := by
  cases p with
  | nil => exact absurd rfl hki
  | @cons _ c _ hic p' =>
    have hcj : c = j := hleaf c hic
    subst hcj
    simp [Walk.support_cons]

lemma support_append_left {T : SimpleGraph ι} {a b c : ι}
    (p : T.Walk a b) (q : T.Walk b c) {x : ι} (hx : x ∈ p.support) :
    x ∈ (p.append q).support := by
  rw [Walk.support_append]
  exact List.mem_append_left _ hx

lemma support_takeUntil_sub {T : SimpleGraph ι} {a b : ι}
    (p : T.Walk a b) {c : ι} (hc : c ∈ p.support) {x : ι}
    (hx : x ∈ (p.takeUntil c hc).support) : x ∈ p.support := by
  rw [← Walk.take_spec p hc]
  exact support_append_left _ _ hx

end TreeHelpers

/-! ## Section 2: Clique Tree Leaf and Structural Obstruction API -/

section CliqueTreeAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every edge of `G` is contained in some bag of `CT`. -/
lemma exists_bag_of_adj {G : SimpleGraph V} (CT : CliqueTree G) {u v : V} (huv : G.Adj u v) :
    ∃ i : CT.ι, u ∈ CT.bag i ∧ v ∈ CT.bag i := by
  have hcl : G.IsClique ({u, v} : Set V) := by
    rintro x (rfl | rfl) y (rfl | rfl) hne
    · exact absurd rfl hne
    · exact huv
    · exact huv.symm
    · exact absurd rfl hne
  obtain ⟨Q, hsub, hmax⟩ := exists_maxClique_superset G hcl
  obtain ⟨i, hi⟩ := CT.bag_surjective Q hmax
  refine ⟨i, ?_, ?_⟩
  · have : u ∈ (CT.bag i : Set V) := hi.symm ▸ hsub (Or.inl rfl)
    exact this
  · have : v ∈ (CT.bag i : Set V) := hi.symm ▸ hsub (Or.inr rfl)
    exact this

/-- Every vertex of `G` belongs to some bag of `CT`. -/
lemma exists_bag_of_mem {G : SimpleGraph V} (CT : CliqueTree G) (v : V) :
    ∃ i : CT.ι, v ∈ CT.bag i := by
  have hcl : G.IsClique ({v} : Set V) := by
    rintro x rfl y rfl hne; exact absurd rfl hne
  obtain ⟨Q, hsub, hmax⟩ := exists_maxClique_superset G hcl
  obtain ⟨i, hi⟩ := CT.bag_surjective Q hmax
  refine ⟨i, ?_⟩
  have : v ∈ (CT.bag i : Set V) := hi.symm ▸ hsub rfl
  exact this

/-- Distinct bags of a clique tree are incomparable, so `CT.bag i \ CT.bag j` is nonempty. -/
lemma bag_sdiff_nonempty {G : SimpleGraph V} (CT : CliqueTree G) {i j : CT.ι} (hne : i ≠ j) :
    (CT.bag i \ CT.bag j).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
  have hsub : (CT.bag i : Set V) ⊆ (CT.bag j : Set V) := Finset.coe_subset.mpr hempty
  have heq_set : (CT.bag j : Set V) = (CT.bag i : Set V) :=
    (CT.bag_maxClique i).2 (CT.bag j : Set V) (CT.bag_maxClique j).1 hsub
  exact hne (CT.bag_injective (Finset.coe_injective heq_set.symm))

/-- A vertex in `CT.bag i \ CT.bag j` for a leaf `i` with unique neighbor `j` belongs ONLY to
`CT.bag i`. -/
lemma unique_bag_of_leaf_sdiff {G : SimpleGraph V} (CT : CliqueTree G) {i j : CT.ι}
    (hleaf : CT.IsLeafWith i j) {s : V} (hs : s ∈ CT.bag i \ CT.bag j) :
    ∀ k : CT.ι, s ∈ CT.bag k → k = i := by
  intro k hsk
  by_contra hki
  obtain ⟨p, hp, _⟩ := CT.isTree.existsUnique_path i k
  have hj_mem : j ∈ p.support := leaf_nbr_mem_path CT.isTree hleaf.1 hleaf.2 hki hp
  have hsj : s ∈ CT.bag j := CT.running_intersection p hp j hj_mem s (Finset.mem_sdiff.mp hs).1 hsk
  exact (Finset.mem_sdiff.mp hs).2 hsj

/-- Every vertex `s ∈ CT.bag i \ CT.bag j` of a leaf bag `i` has `N(s) ⊆ CT.bag i` and is
simplicial in `G`. -/
lemma leaf_sdiff_nbr_subset {G : SimpleGraph V} (CT : CliqueTree G) {i j : CT.ι}
    (hleaf : CT.IsLeafWith i j) {s : V} (hs : s ∈ CT.bag i \ CT.bag j) :
    ∀ w : V, G.Adj s w → w ∈ CT.bag i := by
  intro w hsw
  obtain ⟨k, hsk, hwk⟩ := exists_bag_of_adj CT hsw
  have hki := unique_bag_of_leaf_sdiff CT hleaf hs k hsk
  exact hki ▸ hwk

lemma leaf_sdiff_simplicial {G : SimpleGraph V} (CT : CliqueTree G) {i j : CT.ι}
    (hleaf : CT.IsLeafWith i j) {s : V} (hs : s ∈ CT.bag i \ CT.bag j) :
    IsSimplicial G s := by
  intro u hu v hv huv
  exact (CT.bag_maxClique i).1
    (leaf_sdiff_nbr_subset CT hleaf hs u hu)
    (leaf_sdiff_nbr_subset CT hleaf hs v hv)
    huv

/-- For a leaf `i` with unique neighbor `j` in a clique tree of a `t`-tough graph (`t > 0`),
the separator `K = CT.bag i ∩ CT.bag j` separates `CT.bag i \ CT.bag j` from `CT.bag j \ CT.bag i`,
so `|K| ≥ 2t` and `|CT.bag i| ≥ 2t + 1`. -/
lemma leaf_sep_card_ge {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t) (hG : IsTough G t)
    (CT : CliqueTree G) {i j : CT.ι} (hleaf : CT.IsLeafWith i j) :
    2 * t ≤ ((CT.bag i ∩ CT.bag j).card : ℝ) := by
  have hij_ne : i ≠ j := hleaf.1.ne
  obtain ⟨s, hs⟩ := bag_sdiff_nonempty CT hij_ne
  obtain ⟨z, hz⟩ := bag_sdiff_nonempty CT hij_ne.symm
  let S : Set V := ((CT.bag i ∩ CT.bag j : Finset V) : Set V)
  let M : Set V := ((CT.bag i \ CT.bag j : Finset V) : Set V)
  have hsS : s ∈ Sᶜ := by
    simp only [S, mem_compl_iff, Finset.mem_coe, Finset.mem_inter]
    exact fun h => (Finset.mem_sdiff.mp hs).2 h.2
  have hzS : z ∈ Sᶜ := by
    simp only [S, mem_compl_iff, Finset.mem_coe, Finset.mem_inter]
    exact fun h => (Finset.mem_sdiff.mp hz).2 h.1
  have hM_cl : IsClosedIn G S M := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · simp only [S, mem_compl_iff, Finset.mem_coe, Finset.mem_inter]
      exact fun h => (Finset.mem_sdiff.mp hx).2 h.2
    · have hyi : y ∈ CT.bag i := leaf_sdiff_nbr_subset CT hleaf hx y hxy
      have hyj : y ∉ CT.bag j := fun h => hy (Finset.mem_inter.mpr ⟨hyi, h⟩)
      exact Finset.mem_sdiff.mpr ⟨hyi, hyj⟩
  have hsep : ¬ (G.induce Sᶜ).Reachable ⟨s, hsS⟩ ⟨z, hzS⟩ := by
    intro hr
    have hzM : z ∈ M := reachable_stays_in_closed hM_cl hr hs
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hzM).1
  have hc_gt1 : 1 < numComponents G S := by
    by_contra hle
    push Not at hle
    have hsub : Subsingleton (G.induce Sᶜ).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp hle
    exact hsep (ConnectedComponent.exact (Subsingleton.elim _ _))
  have h2t := card_ge_two_mul_t_of_separator ht hG hc_gt1
  dsimp only [S] at h2t
  rw [Set.ncard_coe_finset] at h2t
  exact h2t

lemma leaf_bag_card_ge {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t) (hG : IsTough G t)
    (CT : CliqueTree G) {i j : CT.ι} (hleaf : CT.IsLeafWith i j) :
    2 * t + 1 ≤ ((CT.bag i).card : ℝ) := by
  have hsep := leaf_sep_card_ge ht hG CT hleaf
  have hne := bag_sdiff_nonempty CT hleaf.1.ne
  have hpos : 1 ≤ (CT.bag i \ CT.bag j).card := Finset.card_pos.mpr hne
  have hsum : (CT.bag i \ CT.bag j).card + (CT.bag i ∩ CT.bag j).card = (CT.bag i).card :=
    Finset.card_sdiff_add_card_inter (CT.bag i) (CT.bag j)
  have hsum_r : ((CT.bag i \ CT.bag j).card : ℝ) + ((CT.bag i ∩ CT.bag j).card : ℝ) =
      ((CT.bag i).card : ℝ) := by exact_mod_cast hsum
  have hpos_r : (1 : ℝ) ≤ ((CT.bag i \ CT.bag j).card : ℝ) := by exact_mod_cast hpos
  linarith

/-- For any two distinct vertices `u, v ∈ CT.bag i ∩ CT.bag j` of a leaf separator,
`|N(u) ∩ N(v)| ≥ 2t` (since `(K \ {u, v}) ∪ {s, z} ⊆ N(u) ∩ N(v)` for `s ∈ bag i \ bag j`
and `z ∈ bag j \ bag i`). -/
lemma leaf_sep_common_nbrs_ge {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t) (hG : IsTough G t)
    (CT : CliqueTree G) {i j : CT.ι} (hleaf : CT.IsLeafWith i j)
    {u v : V} (hu : u ∈ CT.bag i ∩ CT.bag j) (hv : v ∈ CT.bag i ∩ CT.bag j) (huv : u ≠ v) :
    2 * t ≤ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ) := by
  classical
  obtain ⟨s, hs⟩ := bag_sdiff_nonempty CT hleaf.1.ne
  obtain ⟨z, hz⟩ := bag_sdiff_nonempty CT hleaf.1.ne.symm
  let K := CT.bag i ∩ CT.bag j
  let A : Finset V := insert s (insert z ((K.erase u).erase v))
  have huK : u ∈ K := hu
  have hvK : v ∈ K := hv
  have hs_not : s ∉ K := fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mp h).2
  have hz_not : z ∉ K := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp h).1
  have hsz : s ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ (Finset.mem_sdiff.mp hs).1)
  have hA_card : A.card = K.card := by
    have h1 : ((K.erase u).erase v).card = K.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvK⟩),
        Finset.card_erase_of_mem huK]
      omega
    have h2 : 2 ≤ K.card := by
      have : ({u, v} : Finset V) ⊆ K := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      simpa [Finset.card_pair huv] using this
    have hz_not' : z ∉ (K.erase u).erase v := fun h =>
      hz_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hs_not' : s ∉ insert z ((K.erase u).erase v) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hsz, fun h => hs_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
    rw [Finset.card_insert_of_notMem hs_not', Finset.card_insert_of_notMem hz_not', h1]
    omega
  have hA_sub : (A : Set V) ⊆ G.neighborSet u ∩ G.neighborSet v := by
    intro w hw
    simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hw
    rcases hw with rfl | rfl | ⟨hwv, hwu, hwK⟩
    · refine ⟨(CT.bag_maxClique i).1 (Finset.mem_inter.mp hu).1 (Finset.mem_sdiff.mp hs).1 ?_,
        (CT.bag_maxClique i).1 (Finset.mem_inter.mp hv).1 (Finset.mem_sdiff.mp hs).1 ?_⟩
      · rintro rfl; exact hs_not huK
      · rintro rfl; exact hs_not hvK
    · refine ⟨(CT.bag_maxClique j).1 (Finset.mem_inter.mp hu).2 (Finset.mem_sdiff.mp hz).1 ?_,
        (CT.bag_maxClique j).1 (Finset.mem_inter.mp hv).2 (Finset.mem_sdiff.mp hz).1 ?_⟩
      · rintro rfl; exact hz_not huK
      · rintro rfl; exact hz_not hvK
    · exact ⟨(CT.bag_maxClique i).1 (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hwK).1 hwu.symm,
        (CT.bag_maxClique i).1 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hwK).1 hwv.symm⟩
  have hle : A.card ≤ (G.neighborSet u ∩ G.neighborSet v).ncard := by
    have := Set.ncard_le_ncard hA_sub (Set.toFinite _)
    simpa [Set.ncard_coe_finset] using this
  have hsep := leaf_sep_card_ge ht hG CT hleaf
  rw [← hA_card] at hsep
  exact hsep.trans (by exact_mod_cast hle)

/-- **No Simplicial Neighbor Outside a Leaf Clique**:
In a minimally `t`-tough graph (`t > 1`), no simplicial vertex `s₂ ∉ CT.bag i` can be adjacent
to any vertex of a leaf bag `CT.bag i`. -/
theorem no_simplicial_adj_leaf {G : SimpleGraph V} {t : ℝ}
    (ht : 1 < t) (hG : IsMinimallyTough G t) (CT : CliqueTree G)
    {i j : CT.ι} (hleaf : CT.IsLeafWith i j)
    {s₂ : V} (hs₂ : IsSimplicial G s₂) (hs₂_not : s₂ ∉ CT.bag i) :
    ∀ u ∈ CT.bag i, ¬ G.Adj s₂ u := by
  intro u hui hs₂u
  obtain ⟨s₁, hs₁⟩ := bag_sdiff_nonempty CT hleaf.1.ne
  have hs₁_simp : IsSimplicial G s₁ := leaf_sdiff_simplicial CT hleaf hs₁
  have hs₁_ne : s₁ ≠ s₂ := fun h => hs₂_not (h ▸ (Finset.mem_sdiff.mp hs₁).1)
  have hs₁_nadj : ¬ G.Adj s₁ s₂ := fun h => hs₂_not (leaf_sdiff_nbr_subset CT hleaf hs₁ s₂ h)
  -- u must lie in CT.bag i ∩ CT.bag j (otherwise u ∈ bag i \ bag j, so its neighbor s₂ ∈ bag i!)
  have huj : u ∈ CT.bag j := by
    by_contra hunj
    exact hs₂_not (leaf_sdiff_nbr_subset CT hleaf (Finset.mem_sdiff.mpr ⟨hui, hunj⟩) s₂ hs₂u.symm)
  have huK : u ∈ CT.bag i ∩ CT.bag j := Finset.mem_inter.mpr ⟨hui, huj⟩
  -- Since |CT.bag i ∩ CT.bag j| ≥ 2t > 2, there exists v ∈ (CT.bag i ∩ CT.bag j) \ {u}!
  have hK_ge : 2 * t ≤ ((CT.bag i ∩ CT.bag j).card : ℝ) := leaf_sep_card_ge (by linarith) hG.1.1 CT hleaf
  have hK_ge3 : 3 ≤ (CT.bag i ∩ CT.bag j).card := by
    by_contra hlt
    have hle2 : ((CT.bag i ∩ CT.bag j).card : ℝ) ≤ 2 := by exact_mod_cast (by omega : (CT.bag i ∩ CT.bag j).card ≤ 2)
    linarith
  have herase_ne : ((CT.bag i ∩ CT.bag j).erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem huK]; omega
  obtain ⟨v, hv_er⟩ := herase_ne
  have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
  have hvK : v ∈ CT.bag i ∩ CT.bag j := (Finset.mem_erase.mp hv_er).2
  have hs₁_ne_u : s₁ ≠ u := fun h => (Finset.mem_sdiff.mp hs₁).2 (h ▸ huj)
  have hs₁_ne_v : s₁ ≠ v := fun h => (Finset.mem_sdiff.mp hs₁).2 (h ▸ (Finset.mem_inter.mp hvK).2)
  have hs₁u : G.Adj s₁ u := (CT.bag_maxClique i).1 (Finset.mem_sdiff.mp hs₁).1 hui hs₁_ne_u
  have hs₁v : G.Adj s₁ v := (CT.bag_maxClique i).1 (Finset.mem_sdiff.mp hs₁).1 (Finset.mem_inter.mp hvK).1 hs₁_ne_v
  have hcn := leaf_sep_common_nbrs_ge (by linarith) hG.1.1 CT hleaf huK hvK huv
  exact simplicial_neighbor_obstruction ht hG hs₁_simp hs₂ hs₁_ne hs₁_nadj hs₁u hs₂u hs₁v huv hcn

/-- **Disjoint Leaf Cliques Theorem**:
In a minimally `t`-tough graph (`t > 1`), any two distinct leaf bags of a clique tree are
pairwise disjoint! -/
theorem disjoint_of_leaves {G : SimpleGraph V} {t : ℝ}
    (ht : 1 < t) (hG : IsMinimallyTough G t) (CT : CliqueTree G)
    {i₁ j₁ i₂ j₂ : CT.ι} (hleaf₁ : CT.IsLeafWith i₁ j₁) (hleaf₂ : CT.IsLeafWith i₂ j₂)
    (hne : i₁ ≠ i₂) :
    Disjoint (CT.bag i₁) (CT.bag i₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨s₂, hs₂⟩ := bag_sdiff_nonempty CT hleaf₂.1.ne
  have hs₂_not : s₂ ∉ CT.bag i₁ := fun h => hne (unique_bag_of_leaf_sdiff CT hleaf₂ hs₂ i₁ h)
  have hs₂_ne_u : s₂ ≠ u := fun h => hs₂_not (h ▸ hu₁)
  have hs₂u : G.Adj s₂ u := (CT.bag_maxClique i₂).1 (Finset.mem_sdiff.mp hs₂).1 hu₂ hs₂_ne_u
  exact no_simplicial_adj_leaf ht hG CT hleaf₁ (leaf_sdiff_simplicial CT hleaf₂ hs₂) hs₂_not u hu₁ hs₂u

/-- **Helper**: If `b` is adjacent to `c`, every neighbor `r ≠ c` of `b` is a leaf with unique
neighbor `b`, and `b` has at least one such leaf child `r₀`, then EVERY `y ∈ CT.bag b \ CT.bag c`
belongs to `CT.bag r` for some leaf child `r` of `b` (`CT.T.Adj b r`, `r ≠ c`). -/
lemma leaf_parent_sdiff_mem_leaf {G : SimpleGraph V} {t : ℝ}
    (ht : 1 < t) (hG : IsMinimallyTough G t) (CT : CliqueTree G)
    {b c r₀ : CT.ι} (hbc : CT.T.Adj b c) (hbr₀ : CT.T.Adj b r₀) (hr₀c : r₀ ≠ c)
    (hchildren : ∀ r, CT.T.Adj b r → r ≠ c → CT.IsLeafWith r b)
    {y : V} (hy : y ∈ CT.bag b \ CT.bag c) :
    ∃ r : CT.ι, CT.T.Adj b r ∧ r ≠ c ∧ y ∈ CT.bag r := by
  by_contra hno
  push Not at hno
  -- Prove y ONLY belongs to CT.bag b!
  have hy_only : ∀ k : CT.ι, y ∈ CT.bag k → k = b := by
    intro k hyk
    by_contra hkb
    obtain ⟨p, hp, _⟩ := CT.isTree.existsUnique_path b k
    cases p with
    | nil => exact hkb rfl
    | @cons _ r _ hbr p' =>
      have hyr : y ∈ CT.bag r :=
        CT.running_intersection (.cons hbr p') hp r (by simp [Walk.support_cons]) y
          (Finset.mem_sdiff.mp hy).1 hyk
      by_cases hrc : r = c
      · exact (Finset.mem_sdiff.mp hy).2 (hrc ▸ hyr)
      · exact hno r hbr hrc hyr
  -- Therefore y is simplicial in G!
  have hy_simp : IsSimplicial G y := by
    intro u hu v hv huv
    obtain ⟨ku, hyu, huu⟩ := exists_bag_of_adj CT hu
    obtain ⟨kv, hyv, hvv⟩ := exists_bag_of_adj CT hv
    have hku := hy_only ku hyu
    have hkv := hy_only kv hyv
    exact (CT.bag_maxClique b).1 (hku ▸ huu) (hkv ▸ hvv) huv
  -- And y ∉ CT.bag r₀, while y is adjacent to any u ∈ CT.bag r₀ ∩ CT.bag b (nonempty since |K| ≥ 2t > 2)!
  have hy_not_r₀ : y ∉ CT.bag r₀ := hno r₀ hbr₀ hr₀c
  have hK_ge := leaf_sep_card_ge (by linarith) hG.1.1 CT (hchildren r₀ hbr₀ hr₀c)
  have hK_ne : (CT.bag r₀ ∩ CT.bag b).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have : ((CT.bag r₀ ∩ CT.bag b).card : ℝ) = 0 := by exact_mod_cast (by omega : (CT.bag r₀ ∩ CT.bag b).card = 0)
    linarith
  obtain ⟨u, hu⟩ := hK_ne
  have hy_ne_u : y ≠ u := fun h => hy_not_r₀ (h ▸ (Finset.mem_inter.mp hu).1)
  have hyu : G.Adj y u :=
    (CT.bag_maxClique b).1 (Finset.mem_sdiff.mp hy).1 (Finset.mem_inter.mp hu).2 hy_ne_u
  exact no_simplicial_adj_leaf ht hG CT (hchildren r₀ hbr₀ hr₀c) hy_simp hy_not_r₀ u
    (Finset.mem_inter.mp hu).1 hyu

/-- **Helper**: Under the same setup (`b - c`, every neighbor `r ≠ c` of `b` is a leaf with
unique neighbor `b`), if `r` is a leaf child of `b` and `w ∈ CT.bag r \ CT.bag c`, then
the ONLY bags containing `w` are `CT.bag r` and (possibly) `CT.bag b`; hence
`∀ z, G.Adj w z → z ∈ CT.bag r ∨ z ∈ CT.bag b`. -/
lemma leaf_child_sdiff_nbrs {G : SimpleGraph V} {t : ℝ}
    (ht : 1 < t) (hG : IsMinimallyTough G t) (CT : CliqueTree G)
    {b c r : CT.ι} (hbc : CT.T.Adj b c) (hbr : CT.T.Adj b r) (hrc : r ≠ c)
    (hchildren : ∀ r', CT.T.Adj b r' → r' ≠ c → CT.IsLeafWith r' b)
    {w : V} (hw : w ∈ CT.bag r \ CT.bag c) :
    ∀ z : V, G.Adj w z → z ∈ CT.bag r ∨ z ∈ CT.bag b := by
  intro z hwz
  obtain ⟨k, hwk, hzk⟩ := exists_bag_of_adj CT hwz
  by_cases hkr : k = r
  · exact Or.inl (hkr ▸ hzk)
  · by_cases hkb : k = b
    · exact Or.inr (hkb ▸ hzk)
    · exfalso
      -- Consider unique path from b to k: its first step r' cannot be c (else w ∈ bag c),
      -- cannot be r (since r is a leaf and k ≠ r, b), and cannot be another leaf r' ≠ r (disjoint leaves!)
      have hwb : w ∈ CT.bag b := by
        obtain ⟨p, hp, _⟩ := CT.isTree.existsUnique_path r k
        have hb_mem := leaf_nbr_mem_path CT.isTree (hchildren r hbr hrc).1 (hchildren r hbr hrc).2 hkr hp
        exact CT.running_intersection p hp b hb_mem w (Finset.mem_sdiff.mp hw).1 hwk
      obtain ⟨p, hp, _⟩ := CT.isTree.existsUnique_path b k
      cases p with
      | nil => exact hkb rfl
      | @cons _ r' _ hbr' p' =>
        have hwr' : w ∈ CT.bag r' :=
          CT.running_intersection (.cons hbr' p') hp r' (by simp [Walk.support_cons]) w hwb hwk
        by_cases hr'c : r' = c
        · exact (Finset.mem_sdiff.mp hw).2 (hr'c ▸ hwr')
        · by_cases hr'r : r' = r
          · subst hr'r
            -- p' is a path from r' to k avoiding b (since (.cons hbr' p').IsPath)
            cases p' with
            | nil => exact hkr rfl
            | @cons _ d _ hrd p'' =>
              have hdb : d = b := (hchildren r' hbr' hr'c).2 d hrd
              have hnd := hp.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (hdb ▸ by simp [Walk.support_cons])
          · exact Finset.disjoint_left.mp
              (disjoint_of_leaves ht hG CT (hchildren r hbr hrc) (hchildren r' hbr' hr'c)
                (Ne.symm hr'r))
              (Finset.mem_sdiff.mp hw).1 hwr'

/-- **Master Leaf-Child Bound**:
Suppose `b` is adjacent to `c`, every neighbor `r ≠ c` of `b` is a leaf with unique neighbor `b`,
and `r` is such a leaf child of `b`. Then:
1. `2 ≤ (CT.bag r ∩ CT.bag c).card`,
2. `((CT.bag r \ CT.bag c).card : ℝ) < t`, and
3. `t + 1 < ((CT.bag r ∩ CT.bag c).card : ℝ)`. -/
theorem leaf_child_master_bound {G : SimpleGraph V} {t : ℝ}
    (ht : 1 < t) (hG : IsMinimallyTough G t) (CT : CliqueTree G)
    {b c r : CT.ι} (hbc : CT.T.Adj b c) (hbr : CT.T.Adj b r) (hrc : r ≠ c)
    (hchildren : ∀ r', CT.T.Adj b r' → r' ≠ c → CT.IsLeafWith r' b) :
    2 ≤ (CT.bag r ∩ CT.bag c).card ∧
    ((CT.bag r \ CT.bag c).card : ℝ) < t ∧
    t + 1 < ((CT.bag r ∩ CT.bag c).card : ℝ) := by
  classical
  have hleaf : CT.IsLeafWith r b := hchildren r hbr hrc
  -- By running intersection along r - b - c, CT.bag r ∩ CT.bag c ⊆ CT.bag r ∩ CT.bag b!
  have hrc_sub_rb : CT.bag r ∩ CT.bag c ⊆ CT.bag r ∩ CT.bag b := by
    intro x hx
    have hxr := (Finset.mem_inter.mp hx).1
    have hxc := (Finset.mem_inter.mp hx).2
    have hp : (Walk.cons hbr.symm (.cons hbc .nil)).IsPath := by
      rw [Walk.isPath_def]
      simp [hbr.ne', hrc, hbc.ne]
    have hxb := CT.running_intersection (.cons hbr.symm (.cons hbc .nil)) hp b
      (by simp [Walk.support_cons]) x hxr hxc
    exact Finset.mem_inter.mpr ⟨hxr, hxb⟩
  have hK_ge := leaf_sep_card_ge (by linarith) hG.1.1 CT hleaf
  have hK_ge3 : 3 ≤ (CT.bag r ∩ CT.bag b).card := by
    by_contra hlt
    have : ((CT.bag r ∩ CT.bag b).card : ℝ) ≤ 2 := by exact_mod_cast (by omega : (CT.bag r ∩ CT.bag b).card ≤ 2)
    linarith
  obtain ⟨s, hs⟩ := bag_sdiff_nonempty CT hleaf.1.ne
  have hs_simp := leaf_sdiff_simplicial CT hleaf hs
  -- Part 1: 2 ≤ (CT.bag r ∩ CT.bag c).card
  have hge2 : 2 ≤ (CT.bag r ∩ CT.bag c).card := by
    by_contra hlt2
    -- Pick distinct u, v ∈ CT.bag r ∩ CT.bag b covering CT.bag r ∩ CT.bag c!
    have hex_uv : ∃ u v : V, u ∈ CT.bag r ∩ CT.bag b ∧ v ∈ CT.bag r ∩ CT.bag b ∧ u ≠ v ∧
        ∀ x ∈ CT.bag r ∩ CT.bag c, x = u ∨ x = v := by
      by_cases hempty : (CT.bag r ∩ CT.bag c).Nonempty
      · obtain ⟨u, hu⟩ := hempty
        have huK : u ∈ CT.bag r ∩ CT.bag b := hrc_sub_rb hu
        have her_ne : ((CT.bag r ∩ CT.bag b).erase u).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem huK]; omega
        obtain ⟨v, hv⟩ := her_ne
        refine ⟨u, v, huK, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1.symm, fun x hx => ?_⟩
        left
        by_contra hxu
        have h2 : 2 ≤ (CT.bag r ∩ CT.bag c).card := by
          have : ({x, u} : Finset V) ⊆ CT.bag r ∩ CT.bag c := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          simpa [Finset.card_pair hxu] using this
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hne1 : (CT.bag r ∩ CT.bag b).Nonempty := by rw [← Finset.card_pos]; omega
        obtain ⟨u, huK⟩ := hne1
        have her_ne : ((CT.bag r ∩ CT.bag b).erase u).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem huK]; omega
        obtain ⟨v, hv⟩ := her_ne
        exact ⟨u, v, huK, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1.symm,
          fun x hx => by rw [hempty] at hx; exact False.elim (Finset.notMem_empty x hx)⟩
    obtain ⟨u, v, huK, hvK, huv, hcov⟩ := hex_uv
    have hs_ne_u : s ≠ u := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ (Finset.mem_inter.mp huK).2)
    have hs_ne_v : s ≠ v := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ (Finset.mem_inter.mp hvK).2)
    have hsu : G.Adj s u := (CT.bag_maxClique r).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp huK).1 hs_ne_u
    have hsv : G.Adj s v := (CT.bag_maxClique r).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp hvK).1 hs_ne_v
    have huv_adj : G.Adj u v := (CT.bag_maxClique r).1 (Finset.mem_inter.mp huK).1 (Finset.mem_inter.mp hvK).1 huv
    have hcn := leaf_sep_common_nbrs_ge (by linarith) hG.1.1 CT hleaf huK hvK huv
    obtain ⟨S, huS, hvS, hcn_sub, hsep, hc_gt1, hS_lt⟩ :=
      exists_critical_separator_of_common_nbrs (by linarith) hG huv_adj hcn
    have hW := card_W_lt_t ht hG.1.1 hs_simp hsu hsv huv huS hvS hcn_sub hsep hc_gt1 hS_lt
    dsimp only at hW
    let A : Finset V := ((CT.bag r).erase u).erase v
    have hA_sub : (A : Set V) ⊆ {w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d} := by
      intro w hw
      simp only [A, Finset.mem_coe, Finset.mem_erase] at hw
      obtain ⟨hwv, hwu, hwr⟩ := hw
      have hwS : w ∈ S := hcn_sub ⟨(CT.bag_maxClique r).1 (Finset.mem_inter.mp huK).1 hwr hwu.symm,
        (CT.bag_maxClique r).1 (Finset.mem_inter.mp hvK).1 hwr hwv.symm⟩
      refine ⟨hwS, fun d hd hwd => ?_⟩
      have hw_not_c : w ∉ CT.bag c := fun hwc => by
        rcases hcov w (Finset.mem_inter.mpr ⟨hwr, hwc⟩) with rfl | rfl
        · exact hwu rfl
        · exact hwv rfl
      have hdu : d ≠ u := fun h => hd.2 (Or.inl h)
      have hdv : d ≠ v := fun h => hd.2 (Or.inr h)
      rcases leaf_child_sdiff_nbrs ht hG CT hbc hbr hrc hchildren (Finset.mem_sdiff.mpr ⟨hwr, hw_not_c⟩) d hwd with hdr | hdb
      · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique r).1 (Finset.mem_inter.mp huK).1 hdr hdu.symm,
          (CT.bag_maxClique r).1 (Finset.mem_inter.mp hvK).1 hdr hdv.symm⟩)
      · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique b).1 (Finset.mem_inter.mp huK).2 hdb hdu.symm,
          (CT.bag_maxClique b).1 (Finset.mem_inter.mp hvK).2 hdb hdv.symm⟩)
    have hA_card : A.card + 2 = (CT.bag r).card := by
      have hu_r : u ∈ CT.bag r := (Finset.mem_inter.mp huK).1
      have hv_r : v ∈ (CT.bag r).erase u := Finset.mem_erase.mpr ⟨huv.symm, (Finset.mem_inter.mp hvK).1⟩
      have h1 : A.card + 1 = ((CT.bag r).erase u).card := Finset.card_erase_add_one hv_r
      have h2 : ((CT.bag r).erase u).card + 1 = (CT.bag r).card := Finset.card_erase_add_one hu_r
      omega
    have hle : A.card ≤ {w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d}.ncard := by
      have := Set.ncard_le_ncard hA_sub (Set.toFinite _)
      simpa [Set.ncard_coe_finset] using this
    have hbag_ge := leaf_bag_card_ge (by linarith) hG.1.1 CT hleaf
    have hA_r : (A.card : ℝ) + 2 = ((CT.bag r).card : ℝ) := by exact_mod_cast hA_card
    have hle_r : (A.card : ℝ) ≤ ({w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d}.ncard : ℝ) := by exact_mod_cast hle
    linarith
  -- Part 2: Pick distinct u, v ∈ CT.bag r ∩ CT.bag c, show CT.bag r \ CT.bag c ⊆ W(S), so |bag r \ bag c| < t!
  have hne_rc : (CT.bag r ∩ CT.bag c).Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨u, hurc⟩ := hne_rc
  have her_rc : ((CT.bag r ∩ CT.bag c).erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hurc]; omega
  obtain ⟨v, hv_er⟩ := her_rc
  have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
  have hvrc : v ∈ CT.bag r ∩ CT.bag c := (Finset.mem_erase.mp hv_er).2
  have huK : u ∈ CT.bag r ∩ CT.bag b := hrc_sub_rb hurc
  have hvK : v ∈ CT.bag r ∩ CT.bag b := hrc_sub_rb hvrc
  have hs_ne_u : s ≠ u := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ (Finset.mem_inter.mp huK).2)
  have hs_ne_v : s ≠ v := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ (Finset.mem_inter.mp hvK).2)
  have hsu : G.Adj s u := (CT.bag_maxClique r).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp huK).1 hs_ne_u
  have hsv : G.Adj s v := (CT.bag_maxClique r).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp hvK).1 hs_ne_v
  have huv_adj : G.Adj u v := (CT.bag_maxClique r).1 (Finset.mem_inter.mp huK).1 (Finset.mem_inter.mp hvK).1 huv
  have hcn := leaf_sep_common_nbrs_ge (by linarith) hG.1.1 CT hleaf huK hvK huv
  obtain ⟨S, huS, hvS, hcn_sub, hsep, hc_gt1, hS_lt⟩ :=
    exists_critical_separator_of_common_nbrs (by linarith) hG huv_adj hcn
  have hW := card_W_lt_t ht hG.1.1 hs_simp hsu hsv huv huS hvS hcn_sub hsep hc_gt1 hS_lt
  dsimp only at hW
  have hdiff_sub : ((CT.bag r \ CT.bag c : Finset V) : Set V) ⊆
      {w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d} := by
    intro w hw
    rw [Finset.mem_coe] at hw
    have hwr := (Finset.mem_sdiff.mp hw).1
    have hwc := (Finset.mem_sdiff.mp hw).2
    have hwu : w ≠ u := fun h => hwc (h ▸ (Finset.mem_inter.mp hurc).2)
    have hwv : w ≠ v := fun h => hwc (h ▸ (Finset.mem_inter.mp hvrc).2)
    have hwS : w ∈ S := hcn_sub ⟨(CT.bag_maxClique r).1 (Finset.mem_inter.mp huK).1 hwr hwu.symm,
      (CT.bag_maxClique r).1 (Finset.mem_inter.mp hvK).1 hwr hwv.symm⟩
    refine ⟨hwS, fun d hd hwd => ?_⟩
    have hdu : d ≠ u := fun h => hd.2 (Or.inl h)
    have hdv : d ≠ v := fun h => hd.2 (Or.inr h)
    rcases leaf_child_sdiff_nbrs ht hG CT hbc hbr hrc hchildren hw d hwd with hdr | hdb
    · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique r).1 (Finset.mem_inter.mp huK).1 hdr hdu.symm,
        (CT.bag_maxClique r).1 (Finset.mem_inter.mp hvK).1 hdr hdv.symm⟩)
    · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique b).1 (Finset.mem_inter.mp huK).2 hdb hdu.symm,
        (CT.bag_maxClique b).1 (Finset.mem_inter.mp hvK).2 hdb hdv.symm⟩)
  have hle : (CT.bag r \ CT.bag c).card ≤ {w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d}.ncard := by
    have := Set.ncard_le_ncard hdiff_sub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact this
  have hdiff_lt : ((CT.bag r \ CT.bag c).card : ℝ) < t := lt_of_le_of_lt (by exact_mod_cast hle) hW
  have hbag_ge := leaf_bag_card_ge (by linarith) hG.1.1 CT hleaf
  have hsplit : (CT.bag r \ CT.bag c).card + (CT.bag r ∩ CT.bag c).card = (CT.bag r).card :=
    Finset.card_sdiff_add_card_inter (CT.bag r) (CT.bag c)
  have hsplit_r : ((CT.bag r \ CT.bag c).card : ℝ) + ((CT.bag r ∩ CT.bag c).card : ℝ) =
      ((CT.bag r).card : ℝ) := by exact_mod_cast hsplit
  exact ⟨hge2, hdiff_lt, by linarith⟩

/-- Helper: a clique tree of a minimally `t`-tough graph (`t > 1`) cannot have diameter `≤ 2`. -/
lemma longest_path_ge_three {G : SimpleGraph V} {t : ℝ}
    (ht : 1 < t) (hG : IsMinimallyTough G t) (CT : CliqueTree G)
    {a b : CT.ι} (p : CT.T.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : CT.ι) (q : CT.T.Walk x y), q.IsPath → q.length ≤ p.length) :
    3 ≤ p.length := by
  by_contra hlt
  have hcases : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain ⟨u, v, huv_ne, huv_nadj⟩ := exists_nonadj_of_hasToughness hG.1
    obtain ⟨iu, hu⟩ := exists_bag_of_mem CT u
    obtain ⟨iv, hv⟩ := exists_bag_of_mem CT v
    obtain ⟨q, hq, _⟩ := CT.isTree.existsUnique_path iu iv
    have hq0 : q.length = 0 := by have := hmax iu iv q hq; omega
    have hiuv : iu = iv := by cases q with | nil => rfl | cons _ _ => simp at hq0
    exact huv_nadj ((CT.bag_maxClique iu).1 hu (hiuv ▸ hv) huv_ne)
  · cases p with
    | nil => simp at h1
    | @cons _ c _ hac p' =>
      cases p' with
      | nil =>
        have hleaf_a : CT.IsLeafWith a b := ⟨hac, longest_path_start_isLeaf CT.isTree hac .nil hp hmax⟩
        have hrev : (Walk.cons hac.symm .nil).IsPath := by
          rw [Walk.isPath_def]; simp [hac.ne']
        have hmax_rev : ∀ (x y : CT.ι) (q : CT.T.Walk x y), q.IsPath →
            q.length ≤ (Walk.cons hac.symm .nil).length := fun x y q hq => by
          simpa using hmax x y q hq
        have hleaf_b : CT.IsLeafWith b a := ⟨hac.symm, longest_path_start_isLeaf CT.isTree hac.symm .nil hrev hmax_rev⟩
        have hdisj := disjoint_of_leaves ht hG CT hleaf_a hleaf_b hac.ne
        have hsep := leaf_sep_card_ge (by linarith) hG.1.1 CT hleaf_a
        have hempty : CT.bag a ∩ CT.bag b = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
        rw [hempty] at hsep
        simp at hsep
        linarith
      | cons _ _ => simp at h1
  · cases p with
    | nil => simp at h2
    | @cons _ q₁ _ h01 p1 =>
      cases p1 with
      | nil => simp at h2
      | @cons _ q₂ _ h12 p2 =>
        cases p2 with
        | nil =>
          have h02 : a ≠ b := by
            rintro rfl
            have hnd := hp.support_nodup
            simp [Walk.support_cons] at hnd
          have hchildren : ∀ r, CT.T.Adj q₁ r → r ≠ b → CT.IsLeafWith r q₁ := fun r h1r hr2 =>
            ⟨h1r.symm, longest_path_penultimate_nbr_isLeaf CT.isTree h01 h12 .nil hp hmax h1r hr2⟩
          have hrev := hp.reverse
          have hrev_eq : (Walk.cons h01 (Walk.cons h12 .nil)).reverse =
              Walk.cons h12.symm (Walk.cons h01.symm .nil) := rfl
          rw [hrev_eq] at hrev
          have hmax_rev : ∀ (x y : CT.ι) (q : CT.T.Walk x y), q.IsPath →
              q.length ≤ (Walk.cons h12.symm (Walk.cons h01.symm .nil)).length := fun x y q hq => by
            simpa using hmax x y q hq
          have hleaf_b : CT.IsLeafWith b q₁ :=
            ⟨h12.symm, longest_path_start_isLeaf CT.isTree h12.symm (.cons h01.symm .nil) hrev hmax_rev⟩
          have hge2 := (leaf_child_master_bound ht hG CT h12 h01.symm h02 hchildren).1
          have hdisj := disjoint_of_leaves ht hG CT (hchildren a h01.symm h02) hleaf_b h02
          have hempty : CT.bag a ∩ CT.bag b = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
          rw [hempty] at hge2
          simp at hge2
        | cons _ _ => simp at h2

end CliqueTreeAPI

/-! ## Section 3: The Four Main Theorems -/

section MainTheorems

variable {V : Type*} [Fintype V]

/-- **Main Theorem 1**:
For every finite chordal graph `G` and every real `t` with `1 < t ≤ 2`,
`G` is NOT minimally `t`-tough. -/
theorem no_minimally_tough_chordal_le_two (G : SimpleGraph V) (hchord : IsChordal G)
    {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) : ¬ IsMinimallyTough G t := by
  classical
  intro hG
  have : Nonempty V := nonempty_of_hasToughness hG.1
  have hconn : G.Connected := connected_of_isTough_pos (by linarith) hG.1.1
  obtain ⟨CT⟩ := exists_cliqueTree (Fintype.card V) V G rfl inferInstance hconn hchord
  obtain ⟨q₀, b, p, hp, hmax⟩ := exists_longest_path CT.isTree
  have hd3 := longest_path_ge_three ht1 hG CT p hp hmax
  cases p with
  | nil => simp at hd3
  | @cons _ q₁ _ h01 p1 =>
    cases p1 with
    | nil => simp at hd3
    | @cons _ q₂ _ h12 p2 =>
      have h02 : q₀ ≠ q₂ := by
        rintro rfl
        have hnd := hp.support_nodup
        simp [Walk.support_cons] at hnd
      have hchildren : ∀ r, CT.T.Adj q₁ r → r ≠ q₂ → CT.IsLeafWith r q₁ := fun r h1r hr2 =>
        ⟨h1r.symm, longest_path_penultimate_nbr_isLeaf CT.isTree h01 h12 p2 hp hmax h1r hr2⟩
      obtain ⟨y, hy⟩ := bag_sdiff_nonempty CT h12.ne
      obtain ⟨r, h1r, hr2, hyr⟩ := leaf_parent_sdiff_mem_leaf ht1 hG CT h12 h01.symm h02 hchildren hy
      obtain ⟨s, hs⟩ := bag_sdiff_nonempty CT h1r.ne'
      have hsy : s ≠ y := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ (Finset.mem_sdiff.mp hy).1)
      have hsub : ({s, y} : Finset V) ⊆ CT.bag r \ CT.bag q₂ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, fun hsq2 =>
            hr2 (unique_bag_of_leaf_sdiff CT (hchildren r h1r hr2) hs q₂ hsq2).symm⟩
        · exact Finset.mem_sdiff.mpr ⟨hyr, (Finset.mem_sdiff.mp hy).2⟩
      have hge2 : 2 ≤ (CT.bag r \ CT.bag q₂).card := by
        have := Finset.card_le_card hsub
        simpa [Finset.card_pair hsy] using this
      have hlt_t := (leaf_child_master_bound ht1 hG CT h12 h1r hr2 hchildren).2.1
      have h2_r : (2 : ℝ) ≤ ((CT.bag r \ CT.bag q₂).card : ℝ) := by exact_mod_cast hge2
      linarith

/-- **Main Theorem 2**:
For every finite chordal graph `G` of graph diameter `≤ 2` and every real `t > 1`,
`G` is NOT minimally `t`-tough. -/
theorem no_minimally_tough_chordal_diam_le_two (G : SimpleGraph V)
    (hchord : IsChordal G) (hdiam : DiamLeTwo G) {t : ℝ} (ht : 1 < t) :
    ¬ IsMinimallyTough G t := by
  classical
  intro hG
  have : Nonempty V := nonempty_of_hasToughness hG.1
  have hconn : G.Connected := connected_of_isTough_pos (by linarith) hG.1.1
  obtain ⟨CT⟩ := exists_cliqueTree (Fintype.card V) V G rfl inferInstance hconn hchord
  obtain ⟨q₀, b, p, hp, hmax⟩ := exists_longest_path CT.isTree
  have hd3 := longest_path_ge_three ht hG CT p hp hmax
  have hq₀b : q₀ ≠ b := by
    rintro rfl
    cases p with
    | nil => simp at hd3
    | cons _ q =>
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.end_mem_support q)
  cases p with
  | nil => simp at hd3
  | @cons _ q₁ _ h01 p1 =>
    have hleaf₁ : CT.IsLeafWith q₀ q₁ := ⟨h01, longest_path_start_isLeaf CT.isTree h01 p1 hp hmax⟩
    have hrev := hp.reverse
    cases hpr : (Walk.cons h01 p1).reverse with
    | nil =>
      have hlen := congrArg Walk.length hpr
      simp at hlen
    | @cons _ b₁ _ hb1 p' =>
      rw [hpr] at hrev
      have hmax_rev : ∀ (x y : CT.ι) (q : CT.T.Walk x y), q.IsPath →
          q.length ≤ (Walk.cons hb1 p').length := fun x y q hq => by
        have hlen : (Walk.cons hb1 p').length = (Walk.cons h01 p1).length := by
          rw [← hpr, Walk.length_reverse]
        rw [hlen]; exact hmax x y q hq
      have hleaf₂ : CT.IsLeafWith b b₁ := ⟨hb1, longest_path_start_isLeaf CT.isTree hb1 p' hrev hmax_rev⟩
      obtain ⟨s₁, hs₁⟩ := bag_sdiff_nonempty CT hleaf₁.1.ne
      obtain ⟨s₂, hs₂⟩ := bag_sdiff_nonempty CT hleaf₂.1.ne
      have hs₂_not : s₂ ∉ CT.bag q₀ := fun h => hq₀b (unique_bag_of_leaf_sdiff CT hleaf₂ hs₂ q₀ h)
      have hs_ne : s₁ ≠ s₂ := fun h => hs₂_not (h ▸ (Finset.mem_sdiff.mp hs₁).1)
      have hs_nadj : ¬ G.Adj s₁ s₂ := fun h => hs₂_not (leaf_sdiff_nbr_subset CT hleaf₁ hs₁ s₂ h)
      obtain ⟨w, hw1, hw2⟩ := hdiam s₁ s₂ hs_ne hs_nadj
      have hwi : w ∈ CT.bag q₀ := leaf_sdiff_nbr_subset CT hleaf₁ hs₁ w hw1
      exact no_simplicial_adj_leaf ht hG CT hleaf₁ (leaf_sdiff_simplicial CT hleaf₂ hs₂) hs₂_not w hwi hw2

/-- **Main Theorem 3**:
For every finite graph `G` admitting a clique tree `CT` of diameter `≤ 4` (equivalently
radius `≤ 2`) and every real `t > 1`, `G` is NOT minimally `t`-tough. -/
theorem no_minimally_tough_chordal_cliqueTree_diam_le_four (G : SimpleGraph V)
    (CT : CliqueTree G) (hdiam : CT.DiamLe 4) {t : ℝ} (ht : 1 < t) :
    ¬ IsMinimallyTough G t := by
  classical
  intro hG
  obtain ⟨q₀, b, p, hp, hmax⟩ := exists_longest_path CT.isTree
  have hd3 := longest_path_ge_three ht hG CT p hp hmax
  have hd4 : p.length ≤ 4 := hdiam p hp
  cases p with
  | nil => simp at hd3
  | @cons _ q₁ _ h01 p1 =>
    cases p1 with
    | nil => simp at hd3
    | @cons _ c _ h1c p2 =>
      cases p2 with
      | nil => simp at hd3
      | @cons _ q₃ _ hc3 p3 =>
        have h0c : q₀ ≠ c := by
          rintro rfl
          have hnd := hp.support_nodup
          simp [Walk.support_cons] at hnd
        have h13 : q₁ ≠ q₃ := by
          rintro rfl
          have hnd := hp.of_cons.support_nodup
          simp [Walk.support_cons] at hnd
        have hdist_le_two : ∀ x : CT.ι, ∀ q : CT.T.Walk c x, q.IsPath → q.length ≤ 2 := by
          intro x q hq
          by_contra hgt2
          cases q with
          | nil => simp at hgt2
          | @cons _ r _ hcr q' =>
            by_cases hr1 : r = q₁
            · subst hr1
              have hq'_len : 2 ≤ q'.length := by simp at hgt2; omega
              have hdisj_sup : ∀ z ∈ q'.support, z ∉ (Walk.cons hc3 p3).support := by
                intro z hz hzc
                have hp_a : (Walk.cons hcr (q'.takeUntil z hz)).IsPath :=
                  (hq.of_cons.takeUntil hz).cons (by
                    intro hc_mem
                    have hnd := hq.support_nodup
                    rw [Walk.support_cons, List.nodup_cons] at hnd
                    exact hnd.1 (support_takeUntil_sub q' hz hc_mem))
                have hp_b : ((Walk.cons hc3 p3).takeUntil z hzc).IsPath :=
                  (hp.of_cons.of_cons).takeUntil hzc
                have heq := CT.isTree.existsUnique_path c z |>.unique hp_a hp_b
                cases htb : (Walk.cons hc3 p3).takeUntil z hzc with
                | nil =>
                  rw [htb] at heq; cases heq
                | @cons _ d _ hcd _ =>
                  have hd3_eq : d = q₃ := by
                    have h1 := CT.isTree.isAcyclic.eq_snd_of_adj_start (hp.of_cons.of_cons) hcd
                      (support_takeUntil_sub _ hzc (by simp [htb, Walk.support_cons]))
                    simpa using h1
                  rw [htb] at heq
                  cases heq
                  exact h13 hd3_eq
              have hcat_path : (q'.reverse.append (Walk.cons h1c (.cons hc3 p3))).IsPath := by
                rw [Walk.isPath_def, Walk.support_append]
                have hnd1 : q'.reverse.support.Nodup := hq.of_cons.reverse.support_nodup
                have hnd2 : (Walk.cons hc3 p3).support.Nodup := hp.of_cons.of_cons.support_nodup
                have htail : (Walk.cons h1c (.cons hc3 p3)).support.tail = (Walk.cons hc3 p3).support := rfl
                rw [htail, List.nodup_append]
                refine ⟨hnd1, hnd2, ?_⟩
                intro z hz1 w hw2 hzw
                subst hzw
                rw [Walk.support_reverse, List.mem_reverse] at hz1
                exact hdisj_sup z hz1 hw2
              have hle := hmax x b _ hcat_path
              rw [Walk.length_append, Walk.length_reverse] at hle
              simp only [Walk.length_cons] at hle
              omega
            · have hq0c : (Walk.cons h01 (.cons h1c .nil)).IsPath := by
                rw [Walk.isPath_def]; simp [Walk.support_cons, h01.ne, h0c, h1c.ne]
              have hdisj_sup : ∀ z ∈ (Walk.cons h01 (.cons h1c .nil)).support,
                  z ∉ (Walk.cons hcr q').support.tail := by
                intro z hz hzt
                have hzq : z ∈ q'.support := by simpa [Walk.support_cons] using hzt
                have hz_cases : z = q₀ ∨ z = q₁ ∨ z = c := by simpa [Walk.support_cons] using hz
                rcases hz_cases with hz0 | hz1 | hzc
                · rw [hz0] at hzq
                  have hp_a : (Walk.cons hcr (q'.takeUntil q₀ hzq)).IsPath :=
                    (hq.of_cons.takeUntil hzq).cons (fun hc_mem => by
                      have hnd := hq.support_nodup
                      rw [Walk.support_cons, List.nodup_cons] at hnd
                      exact hnd.1 (support_takeUntil_sub q' hzq hc_mem))
                  have hp_b : (Walk.cons h1c.symm (.cons h01.symm .nil)).IsPath := hq0c.reverse
                  have heq := CT.isTree.existsUnique_path c q₀ |>.unique hp_a hp_b
                  have hsnd := congrArg Walk.snd heq
                  simp only [Walk.snd_cons] at hsnd
                  exact hr1 hsnd
                · rw [hz1] at hzq
                  have hp_a : (Walk.cons hcr (q'.takeUntil q₁ hzq)).IsPath :=
                    (hq.of_cons.takeUntil hzq).cons (fun hc_mem => by
                      have hnd := hq.support_nodup
                      rw [Walk.support_cons, List.nodup_cons] at hnd
                      exact hnd.1 (support_takeUntil_sub q' hzq hc_mem))
                  have hp_b : (Walk.cons h1c.symm .nil).IsPath := by
                    rw [Walk.isPath_def]; simp [h1c.ne']
                  have heq := CT.isTree.existsUnique_path c q₁ |>.unique hp_a hp_b
                  have hsnd := congrArg Walk.snd heq
                  simp only [Walk.snd_cons] at hsnd
                  exact hr1 hsnd
                · rw [hzc] at hzq
                  have hnd := hq.support_nodup
                  rw [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 hzq
              have hcat_path : ((Walk.cons h01 (.cons h1c .nil)).append (.cons hcr q')).IsPath := by
                rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
                refine ⟨hq0c.support_nodup, hq.of_cons.support_nodup, ?_⟩
                intro z hz1 w hw2 hzw
                subst hzw
                exact hdisj_sup z hz1 hw2
              have hle := hdiam _ hcat_path
              rw [Walk.length_append] at hle
              simp only [Walk.length_cons, Walk.length_nil] at hle hgt2
              omega
        have hnbr_children : ∀ b, CT.T.Adj b c → ∀ r, CT.T.Adj b r → r ≠ c → CT.IsLeafWith r b := by
          intro b hbc r hbr hrc
          refine ⟨hbr.symm, fun s hrs => ?_⟩
          by_contra hsb
          have hp2 : (Walk.cons hbc.symm (.cons hbr .nil)).IsPath := by
            rw [Walk.isPath_def]; simp [hbc.ne', hrc.symm, hbr.ne]
          have hrev_not : s ∉ (Walk.cons hbc.symm (.cons hbr .nil)).reverse.support :=
            notMem_support_of_adj_ne_snd CT.isTree.isAcyclic hrs.symm hp2.reverse
              (fun d _ _ heq => by cases heq; exact hsb)
          have hp3 : (Walk.cons hrs.symm (Walk.cons hbc.symm (.cons hbr .nil)).reverse).IsPath :=
            isPath_cons_of_ne_snd CT.isTree.isAcyclic hrs.symm hp2.reverse hrev_not
          have hle := hdist_le_two s _ hp3.reverse
          simp only [Walk.length_reverse, Walk.length_cons, Walk.length_nil] at hle
          omega
        let L1 : Finset CT.ι := Finset.univ.filter fun f => CT.IsLeafWith f c
        let L2 : Finset CT.ι := Finset.univ.filter fun r => ∃ b, CT.T.Adj b c ∧ r ≠ c ∧ CT.IsLeafWith r b
        have hq₀_L2 : q₀ ∈ L2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁, h1c, h0c, hnbr_children q₁ h1c q₀ h01.symm h0c⟩
        -- L1 and L2 are disjoint!
        have hL12_disj : Disjoint L1 L2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2
          obtain ⟨b, hbc, hxc, h2⟩ := (Finset.mem_filter.mp hx2).2
          have hbc_eq : b = c := h1.2 b h2.1
          exact hbc.ne hbc_eq
        -- Every node in L1 ∪ L2 is a leaf of CT, so their bags are pairwise disjoint!
        have hall_leaf : ∀ x ∈ L1 ∪ L2, ∃ j, CT.IsLeafWith x j := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact ⟨c, (Finset.mem_filter.mp hx1).2⟩
          · obtain ⟨b, _, _, hb⟩ := (Finset.mem_filter.mp hx2).2
            exact ⟨b, hb⟩
        have hdisj_bags : Pairwise fun x y : ↑(L1 ∪ L2) => Disjoint (CT.bag x.1) (CT.bag y.1) := by
          intro x y hxy
          obtain ⟨jx, hxj⟩ := hall_leaf x.1 x.2
          obtain ⟨jy, hyj⟩ := hall_leaf y.1 y.2
          exact disjoint_of_leaves ht hG CT hxj hyj (fun h => hxy (Subtype.ext h))
        -- Pick distinct u, v ∈ CT.bag q₀ ∩ CT.bag c!
        have h0c : q₀ ≠ c := by
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          exact hnd.1.2.1
        have hq₀_bound := leaf_child_master_bound ht hG CT h1c h01.symm h0c (hnbr_children q₁ h1c)
        have hne_0c : (CT.bag q₀ ∩ CT.bag c).Nonempty := by rw [← Finset.card_pos]; omega
        obtain ⟨u, hu0c⟩ := hne_0c
        have her_0c : ((CT.bag q₀ ∩ CT.bag c).erase u).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hu0c]; omega
        obtain ⟨v, hv_er⟩ := her_0c
        have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
        have hv0c : v ∈ CT.bag q₀ ∩ CT.bag c := (Finset.mem_erase.mp hv_er).2
        -- By running intersection along q₀ - q₁ - c, u, v ∈ CT.bag q₀ ∩ CT.bag q₁!
        have hpath01c : (Walk.cons h01 (.cons h1c .nil)).IsPath := by
          rw [Walk.isPath_def]; simp [h01.ne, h0c, h1c.ne]
        have hu1 : u ∈ CT.bag q₁ :=
          CT.running_intersection _ hpath01c q₁ (by simp [Walk.support_cons]) u
            (Finset.mem_inter.mp hu0c).1 (Finset.mem_inter.mp hu0c).2
        have hv1 : v ∈ CT.bag q₁ :=
          CT.running_intersection _ hpath01c q₁ (by simp [Walk.support_cons]) v
            (Finset.mem_inter.mp hv0c).1 (Finset.mem_inter.mp hv0c).2
        have huK : u ∈ CT.bag q₀ ∩ CT.bag q₁ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu0c).1, hu1⟩
        have hvK : v ∈ CT.bag q₀ ∩ CT.bag q₁ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv0c).1, hv1⟩
        have hleaf_q₀ : CT.IsLeafWith q₀ q₁ := hnbr_children q₁ h1c q₀ h01.symm h0c
        have huv_adj : G.Adj u v := (CT.bag_maxClique q₀).1 (Finset.mem_inter.mp hu0c).1 (Finset.mem_inter.mp hv0c).1 huv
        have hcn := leaf_sep_common_nbrs_ge (by linarith) hG.1.1 CT hleaf_q₀ huK hvK huv
        obtain ⟨S, huS, hvS, hcn_sub, hsep, hc_gt1, hS_lt⟩ :=
          exists_critical_separator_of_common_nbrs (by linarith) hG huv_adj hcn
        -- Note: bag c \ {u, v} ⊆ S, bag q₁ \ {u, v} ⊆ S, bag q₀ \ {u, v} ⊆ S!
        have hbag_c_sub : ∀ w ∈ CT.bag c, w ≠ u → w ≠ v → w ∈ S := fun w hwc hwu hwv =>
          hcn_sub ⟨(CT.bag_maxClique c).1 (Finset.mem_inter.mp hu0c).2 hwc hwu.symm,
            (CT.bag_maxClique c).1 (Finset.mem_inter.mp hv0c).2 hwc hwv.symm⟩
        have hbag_q₁_sub : ∀ w ∈ CT.bag q₁, w ≠ u → w ≠ v → w ∈ S := fun w hw1 hwu hwv =>
          hcn_sub ⟨(CT.bag_maxClique q₁).1 hu1 hw1 hwu.symm,
            (CT.bag_maxClique q₁).1 hv1 hw1 hwv.symm⟩
        have hbag_q₀_sub : ∀ w ∈ CT.bag q₀, w ≠ u → w ≠ v → w ∈ S := fun w hw0 hwu hwv =>
          hcn_sub ⟨(CT.bag_maxClique q₀).1 (Finset.mem_inter.mp hu0c).1 hw0 hwu.symm,
            (CT.bag_maxClique q₀).1 (Finset.mem_inter.mp hv0c).1 hw0 hwv.symm⟩
        -- UPPER BOUND on numComponents G S: Sᶜ is covered by {u, v} and {bag x | x ∈ (L1 ∪ L2).erase q₀}!
        let I := Option ↑((L1 ∪ L2).erase q₀)
        let P : I → Set V
          | none => {u, v}
          | some x => (CT.bag x.1 : Set V)
        have hP_clique : ∀ i : I, G.IsClique (P i) := by
          rintro (_ | x)
          · rintro a (rfl | rfl) b (rfl | rfl) hab
            · exact absurd rfl hab
            · exact huv_adj
            · exact huv_adj.symm
            · exact absurd rfl hab
          · exact (CT.bag_maxClique x.1).1
        have hP_cov : ∀ w ∈ Sᶜ, ∃ i : I, w ∈ P i := by
          intro w hwS
          by_cases hwuv : w = u ∨ w = v
          · exact ⟨none, hwuv⟩
          · push Not at hwuv
            obtain ⟨hwu, hwv⟩ := hwuv
            have hw_not_c : w ∉ CT.bag c := fun hwc => hwS (hbag_c_sub w hwc hwu hwv)
            have hw_not_q1 : w ∉ CT.bag q₁ := fun hw1 => hwS (hbag_q₁_sub w hw1 hwu hwv)
            have hw_not_q0 : w ∉ CT.bag q₀ := fun hw0 => hwS (hbag_q₀_sub w hw0 hwu hwv)
            obtain ⟨k, hwk⟩ := exists_bag_of_mem CT w
            obtain ⟨qk, hqk, _⟩ := CT.isTree.existsUnique_path c k
            have hqk_len := hdist_le_two k qk hqk
            cases qk with
            | nil => exact absurd hwk hw_not_c
            | @cons _ b₁ _ hcb1 qk' =>
              cases qk' with
              | nil =>
                -- k is a neighbor of c!
                by_cases hk_leaf : CT.IsLeafWith k c
                · have hmem : k ∈ (L1 ∪ L2).erase q₀ :=
                    Finset.mem_erase.mpr ⟨fun h => hw_not_q0 (h ▸ hwk),
                      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_leaf⟩)⟩
                  exact ⟨some ⟨k, hmem⟩, hwk⟩
                · -- k is a non-leaf neighbor of c, so k has some neighbor r' ≠ c!
                  have hex_r' : ∃ r', CT.T.Adj k r' ∧ r' ≠ c := by
                    by_contra hno; push Not at hno
                    exact hk_leaf ⟨hcb1.symm, hno⟩
                  obtain ⟨r', hkr', hr'c⟩ := hex_r'
                  -- By leaf_parent_sdiff_mem_leaf, w ∈ CT.bag k \ CT.bag c lies in some leaf child r'' of k!
                  obtain ⟨r'', hkr'', hr''c, hwr''⟩ :=
                    leaf_parent_sdiff_mem_leaf ht hG CT hcb1.symm hkr' hr'c
                      (hnbr_children k hcb1.symm) (Finset.mem_sdiff.mpr ⟨hwk, hw_not_c⟩)
                  have hr''_L2 : r'' ∈ L2 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hcb1.symm, hr''c,
                      hnbr_children k hcb1.symm r'' hkr'' hr''c⟩
                  have hmem : r'' ∈ (L1 ∪ L2).erase q₀ :=
                    Finset.mem_erase.mpr ⟨fun h => hw_not_q0 (h ▸ hwr''), Finset.mem_union_right _ hr''_L2⟩
                  exact ⟨some ⟨r'', hmem⟩, hwr''⟩
              | @cons _ r₁ _ hb1r1 qk'' =>
                cases qk'' with
                | nil =>
                  -- k is at distance 2 from c!
                  have hkc : k ≠ c := by
                    have hnd := hqk.support_nodup
                    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                      List.not_mem_nil, or_false, not_or] at hnd
                    exact Ne.symm hnd.1.2
                  have hk_L2 : k ∈ L2 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₁, hcb1.symm, hkc,
                      hnbr_children b₁ hcb1.symm k hb1r1 hkc⟩
                  have hmem : k ∈ (L1 ∪ L2).erase q₀ :=
                    Finset.mem_erase.mpr ⟨fun h => hw_not_q0 (h ▸ hwk), Finset.mem_union_right _ hk_L2⟩
                  exact ⟨some ⟨k, hmem⟩, hwk⟩
                | cons _ _ => simp at hqk_len
        have hc_le : numComponents G S ≤ L1.card + L2.card := by
          have h1 := numComponents_le_of_clique_cover hP_cov hP_clique
          have hcardI : Fintype.card I = ((L1 ∪ L2).erase q₀).card + 1 := by
            dsimp only [I]
            rw [Fintype.card_option, Fintype.card_coe]
          have hmem_q₀ : q₀ ∈ L1 ∪ L2 := Finset.mem_union_right _ hq₀_L2
          have h2 : ((L1 ∪ L2).erase q₀).card + 1 = (L1 ∪ L2).card := Finset.card_erase_add_one hmem_q₀
          have h3 : (L1 ∪ L2).card = L1.card + L2.card := Finset.card_union_of_disjoint hL12_disj
          omega
        -- LOWER BOUND on |S|:
        -- Disjoint subsets of S: (CT.bag c \ {u, v}) and (CT.bag q₀ \ CT.bag c)!
        let S1 : Finset V := ((CT.bag c).erase u).erase v
        let S2 : Finset V := CT.bag q₀ \ CT.bag c
        have hS12_disj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_sdiff.mp hw2).2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1))
        have hS12_sub : ((S1 ∪ S2 : Finset V) : Set V) ⊆ S := by
          intro w hw
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hw1 | hw2
          · simp only [S1, Finset.mem_erase] at hw1
            exact hbag_c_sub w hw1.2.2 hw1.2.1 hw1.1
          · have hwr := (Finset.mem_sdiff.mp hw2).1
            have hwc := (Finset.mem_sdiff.mp hw2).2
            exact hbag_q₀_sub w hwr (fun h => hwc (h ▸ (Finset.mem_inter.mp hu0c).2))
              (fun h => hwc (h ▸ (Finset.mem_inter.mp hv0c).2))
        have hS_ge1 : S1.card + S2.card ≤ S.ncard := by
          have hle := Set.ncard_le_ncard hS12_sub (Set.toFinite S)
          rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hS12_disj] at hle
          exact hle
        have hS1_card : S1.card + 2 = (CT.bag c).card := by
          have huc : u ∈ CT.bag c := (Finset.mem_inter.mp hu0c).2
          have hvc : v ∈ (CT.bag c).erase u := Finset.mem_erase.mpr ⟨huv.symm, (Finset.mem_inter.mp hv0c).2⟩
          have h1 : S1.card + 1 = ((CT.bag c).erase u).card := Finset.card_erase_add_one hvc
          have h2 : ((CT.bag c).erase u).card + 1 = (CT.bag c).card := Finset.card_erase_add_one huc
          omega
        -- Lower bound |CT.bag c| by summing the pairwise disjoint intersections `CT.bag x ∩ CT.bag c` over x ∈ L1 ∪ L2!
        have hbi_disj : Set.PairwiseDisjoint ((L1 ∪ L2 : Finset CT.ι) : Set CT.ι) (fun x => CT.bag x ∩ CT.bag c) := by
          intro x hx y hy hxy
          exact (hdisj_bags (show (⟨x, hx⟩ : ↑(L1 ∪ L2)) ≠ ⟨y, hy⟩ from fun h => hxy (congrArg Subtype.val h))).mono
            Finset.inter_subset_left Finset.inter_subset_left
        have hbi_sub : (L1 ∪ L2).biUnion (fun x => CT.bag x ∩ CT.bag c) ⊆ CT.bag c := by
          intro w hw
          obtain ⟨x, _, hwx⟩ := Finset.mem_biUnion.mp hw
          exact (Finset.mem_inter.mp hwx).2
        have hbag_c_ge : (∑ x ∈ L1 ∪ L2, (CT.bag x ∩ CT.bag c).card) ≤ (CT.bag c).card := by
          rw [← Finset.card_biUnion hbi_disj]
          exact Finset.card_le_card hbi_sub
        rw [Finset.sum_union hL12_disj] at hbag_c_ge
        -- Bound the L1 sum (each term ≥ 2t) and L2 sum (q₀ term + remaining L2.erase q₀ terms each ≥ t + 1)!
        have hsum_L1 : (L1.card : ℝ) * (2 * t) ≤ ∑ x ∈ L1, ((CT.bag x ∩ CT.bag c).card : ℝ) := by
          calc (L1.card : ℝ) * (2 * t)
              = ∑ _x ∈ L1, (2 * t) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ L1, ((CT.bag x ∩ CT.bag c).card : ℝ) := by
                apply Finset.sum_le_sum
                intro f hf
                exact leaf_sep_card_ge (by linarith) hG.1.1 CT (Finset.mem_filter.mp hf).2
        have hsum_L2_rest : ((L2.erase q₀).card : ℝ) * (t + 1) ≤
            ∑ x ∈ L2.erase q₀, ((CT.bag x ∩ CT.bag c).card : ℝ) := by
          calc ((L2.erase q₀).card : ℝ) * (t + 1)
              = ∑ _x ∈ L2.erase q₀, (t + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ L2.erase q₀, ((CT.bag x ∩ CT.bag c).card : ℝ) := by
                apply Finset.sum_le_sum
                intro r hr
                obtain ⟨b', hb'c, hrc, hleaf'⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
                exact le_of_lt (leaf_child_master_bound ht hG CT hb'c hleaf'.1.symm hrc (hnbr_children b' hb'c)).2.2
        have hsum_L2 : ∑ x ∈ L2, ((CT.bag x ∩ CT.bag c).card : ℝ) =
            ((CT.bag q₀ ∩ CT.bag c).card : ℝ) + ∑ x ∈ L2.erase q₀, ((CT.bag x ∩ CT.bag c).card : ℝ) :=
          (Finset.add_sum_erase L2 (fun x => ((CT.bag x ∩ CT.bag c).card : ℝ)) hq₀_L2).symm
        -- Combine: |bag q₀ ∩ bag c| + |S2| = |bag q₀| ≥ 2t + 1!
        have hq₀_split : S2.card + (CT.bag q₀ ∩ CT.bag c).card = (CT.bag q₀).card :=
          Finset.card_sdiff_add_card_inter (CT.bag q₀) (CT.bag c)
        have hq₀_card := leaf_bag_card_ge (by linarith) hG.1.1 CT hleaf_q₀
        have hL2_er : (L2.erase q₀).card + 1 = L2.card := Finset.card_erase_add_one hq₀_L2
        -- Cast everything to ℝ and finish with nlinarith!
        have hS_ge1_r : (S1.card : ℝ) + (S2.card : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS_ge1
        have hS1_r : (S1.card : ℝ) + 2 = ((CT.bag c).card : ℝ) := by exact_mod_cast hS1_card
        have hbag_c_r : (∑ x ∈ L1, ((CT.bag x ∩ CT.bag c).card : ℝ)) +
            (∑ x ∈ L2, ((CT.bag x ∩ CT.bag c).card : ℝ)) ≤ ((CT.bag c).card : ℝ) := by
          exact_mod_cast hbag_c_ge
        have hq₀_split_r : (S2.card : ℝ) + ((CT.bag q₀ ∩ CT.bag c).card : ℝ) = ((CT.bag q₀).card : ℝ) := by
          exact_mod_cast hq₀_split
        have hL2_er_r : ((L2.erase q₀).card : ℝ) + 1 = (L2.card : ℝ) := by exact_mod_cast hL2_er
        have hc_le_r : (numComponents G S : ℝ) ≤ (L1.card : ℝ) + (L2.card : ℝ) := by exact_mod_cast hc_le
        have hL12_ge2 : (2 : ℝ) ≤ (L1.card : ℝ) + (L2.card : ℝ) := by
          have : 2 ≤ L1.card + L2.card := by omega
          exact_mod_cast this
        have hL1_nn : (0 : ℝ) ≤ (L1.card : ℝ) := Nat.cast_nonneg _
        have hL2_ge1 : (1 : ℝ) ≤ (L2.card : ℝ) := by
          have : 1 ≤ L2.card := Finset.card_pos.mpr ⟨q₀, hq₀_L2⟩
          exact_mod_cast this
        -- Note: (L1.card : ℝ) * t + (L2.card : ℝ) - 2 ≥ 0 because:
        --   (L1.card * t + L2.card - 2) = L1.card * (t - 1) + (L1.card + L2.card - 2) ≥ 0!
        have hkey : 0 ≤ (L1.card : ℝ) * (t - 1) + ((L1.card : ℝ) + (L2.card : ℝ) - 2) := by
          nlinarith
        nlinarith

/-- **Main Theorem 4 (Minimum Order Lower Bound for `2 < t ≤ 3`)**:
Every finite minimally `t`-tough chordal graph with `2 < t ≤ 3` has at least `24` vertices.
(Its clique tree has diameter `≥ 5` and at least `4` pairwise disjoint leaf maximal cliques
each of cardinality `≥ 6`.) -/
theorem card_ge_24_of_minimally_tough_chordal_le_three (G : SimpleGraph V) (hchord : IsChordal G)
    {t : ℝ} (ht2 : 2 < t) (ht3 : t ≤ 3) (hG : IsMinimallyTough G t) :
    24 ≤ Fintype.card V := by
  classical
  have ht1 : 1 < t := by linarith
  haveI : Nonempty V := nonempty_of_hasToughness hG.1
  have hconn : G.Connected := connected_of_isTough_pos (by linarith) hG.1.1
  obtain ⟨CT⟩ := exists_cliqueTree (Fintype.card V) V G rfl inferInstance hconn hchord
  obtain ⟨a, b, p, hp, hmax⟩ := exists_longest_path CT.isTree
  -- By Main Theorem 3, diameter is ≥ 5!
  have hd5 : 5 ≤ p.length := by
    by_contra hlt5
    have hdiam : CT.DiamLe 4 := fun {x y} q hq => by
      have := hmax x y q hq; omega
    exact no_minimally_tough_chordal_cliqueTree_diam_le_four G CT hdiam ht1 hG
  -- Helper: on any longest path q₀ - q₁ - q₂ - q₃ - ... of length ≥ 5, there exist TWO distinct
  -- leaves l₁, l₂ in the q₂-side of edge (q₂, q₃) (i.e., q₃ is NOT on the path from q₂ to lᵢ)!
  have two_leaves_at_end : ∀ {u₀ u₁ u₂ u₃ w : CT.ι}
      (h01 : CT.T.Adj u₀ u₁) (h12 : CT.T.Adj u₁ u₂) (h23 : CT.T.Adj u₂ u₃) (p' : CT.T.Walk u₃ w),
      (Walk.cons h01 (.cons h12 (.cons h23 p'))).IsPath →
      (∀ (x y : CT.ι) (q : CT.T.Walk x y), q.IsPath →
        q.length ≤ (Walk.cons h01 (.cons h12 (.cons h23 p'))).length) →
      ∃ l₁ l₂ : CT.ι, l₁ ≠ l₂ ∧ CT.IsLeaf l₁ ∧ CT.IsLeaf l₂ ∧
        (∀ r : CT.T.Walk u₃ l₁, r.IsPath → u₂ ∈ r.support) ∧
        (∀ r : CT.T.Walk u₃ l₂, r.IsPath → u₂ ∈ r.support) := by
    intro u₀ u₁ u₂ u₃ w h01 h12 h23 p' hp_end hmax_end
    have h02 : u₀ ≠ u₂ := by
      rintro rfl
      have hnd := hp_end.support_nodup
      simp [Walk.support_cons] at hnd
    have h03 : u₀ ≠ u₃ := by
      intro h; subst u₀
      have hnd := hp_end.support_nodup
      have hmem : u₃ ∈ p'.support := Walk.start_mem_support p'
      simp [Walk.support_cons, hmem] at hnd
    have h13 : u₁ ≠ u₃ := by
      intro h; subst u₁
      have hnd := hp_end.of_cons.support_nodup
      have hmem : u₃ ∈ p'.support := Walk.start_mem_support p'
      simp [Walk.support_cons, hmem] at hnd
    have hchildren : ∀ r, CT.T.Adj u₁ r → r ≠ u₂ → CT.IsLeafWith r u₁ := fun r h1r hr2 =>
      ⟨h1r.symm, longest_path_penultimate_nbr_isLeaf CT.isTree h01 h12 (.cons h23 p') hp_end hmax_end h1r hr2⟩
    have hleaf_u₀ : CT.IsLeafWith u₀ u₁ := hchildren u₀ h01.symm h02
    have hu₀_via_u₂ : ∀ r : CT.T.Walk u₃ u₀, r.IsPath → u₂ ∈ r.support := by
      intro r hr
      have hp3 : (Walk.cons h23.symm (.cons h12.symm (.cons h01.symm .nil))).IsPath := by
        rw [Walk.isPath_def]; simp [h23.ne', h13.symm, h03.symm, h12.ne', h02.symm, h01.ne']
      have heq := CT.isTree.existsUnique_path u₃ u₀ |>.unique hr hp3
      rw [heq]; simp [Walk.support_cons]
    -- Case 1: u₁ has another neighbor r ∉ {u₀, u₂}
    by_cases hex1 : ∃ r : CT.ι, CT.T.Adj u₁ r ∧ r ≠ u₀ ∧ r ≠ u₂
    · obtain ⟨r, h1r, hr0, hr2⟩ := hex1
      have hleaf_r := hchildren r h1r hr2
      refine ⟨u₀, r, hr0.symm, ⟨u₁, hleaf_u₀⟩, ⟨u₁, hleaf_r⟩, hu₀_via_u₂, fun q hq => ?_⟩
      have hr3 : r ≠ u₃ := by
        intro h; subst r
        have h1 : (Walk.cons h1r .nil).IsPath := by rw [Walk.isPath_def]; simp [h1r.ne]
        have h2 : (Walk.cons h12 (.cons h23 .nil)).IsPath := by
          rw [Walk.isPath_def]; simp [h12.ne, h13, h23.ne]
        have hlen := congrArg Walk.length (CT.isTree.existsUnique_path u₁ u₃ |>.unique h1 h2)
        simp at hlen
      have hp3 : (Walk.cons h23.symm (.cons h12.symm (.cons h1r .nil))).IsPath := by
        rw [Walk.isPath_def]; simp [h23.ne', h13.symm, hr3.symm, h12.ne', hr2.symm, h1r.ne]
      have heq := CT.isTree.existsUnique_path u₃ r |>.unique hq hp3
      rw [heq]; simp [Walk.support_cons]
    · push Not at hex1
      -- Case 2: u₂ has another neighbor b' ∉ {u₁, u₃}
      by_cases hex2 : ∃ b' : CT.ι, CT.T.Adj u₂ b' ∧ b' ≠ u₁ ∧ b' ≠ u₃
      · obtain ⟨b', h2b', hb'1, hb'3⟩ := hex2
        obtain ⟨l₂, p₂, hlp2, hl2_uniq, ql, hql, hb'_mem, hl2_ne_u2⟩ :=
          exists_leaf_in_subtree CT.isTree h2b'
        -- l₂ ≠ u₀ (since path u₂ → l₂ starts with b' ≠ u₁ while path u₂ → u₀ starts with u₁!)
        have hl2_ne_u0 : l₂ ≠ u₀ := by
          intro hl2_eq
          subst l₂
          have hp2 : (Walk.cons h12.symm (.cons h01.symm .nil)).IsPath := by
            rw [Walk.isPath_def]; simp [h12.ne', h02.symm, h01.ne']
          have heq := CT.isTree.existsUnique_path u₂ u₀ |>.unique hql hp2
          rw [heq] at hb'_mem
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hb'_mem
          rcases hb'_mem with hb | hb | hb
          · exact h2b'.ne hb.symm
          · exact hb'1 hb
          · subst b'
            have h1 : (Walk.cons h2b' .nil).IsPath := by rw [Walk.isPath_def]; simp [h2b'.ne]
            have hlen := congrArg Walk.length (CT.isTree.existsUnique_path u₂ u₀ |>.unique h1 hp2)
            simp at hlen
        -- And path from u₃ to l₂ passes through u₂ (since u₃ ∉ ql.support!)
        have hu3_not : u₃ ∉ ql.support := by
          intro hu3_mem
          have hsnd := CT.isTree.isAcyclic.eq_snd_of_adj_start hql h23 hu3_mem
          cases ql with
          | nil => exact hl2_ne_u2 rfl
          | @cons _ d _ h2d ql' =>
            have h1 := CT.isTree.isAcyclic.eq_snd_of_adj_start hql h2b' hb'_mem
            simp only [Walk.snd_cons] at h1 hsnd
            exact hb'3 (h1.trans hsnd.symm)
        have hpath3 : (Walk.cons h23.symm ql).IsPath :=
          isPath_cons_of_ne_snd CT.isTree.isAcyclic h23.symm hql hu3_not
        refine ⟨u₀, l₂, hl2_ne_u0.symm, ⟨u₁, hleaf_u₀⟩, ⟨p₂, hlp2, hl2_uniq⟩, hu₀_via_u₂, fun q hq => ?_⟩
        have heq := CT.isTree.existsUnique_path u₃ l₂ |>.unique hq hpath3
        rw [heq]; simp [Walk.support_cons]
      · -- Case 3: Both u₁ and u₂ have degree 2! Derive a contradiction using t ≤ 3!
        push Not at hex2
        exfalso
        have hu₁_deg2 : ∀ r, CT.T.Adj u₁ r → r = u₀ ∨ r = u₂ := fun r h1r => by
          by_cases h0 : r = u₀
          · exact Or.inl h0
          · exact Or.inr (hex1 r h1r h0)
        have hu₂_deg2 : ∀ r, CT.T.Adj u₂ r → r = u₁ ∨ r = u₃ := fun r h2r => by
          by_cases h1 : r = u₁
          · exact Or.inl h1
          · exact Or.inr (hex2 r h2r h1)
        -- Every vertex w ∈ (bag u₀ ∪ bag u₁ ∪ bag u₂) \ bag u₃ ONLY belongs to {u₀, u₁, u₂}!
        have honly_012 : ∀ w : V, w ∈ CT.bag u₀ ∪ CT.bag u₁ ∪ CT.bag u₂ → w ∉ CT.bag u₃ →
            ∀ k : CT.ι, w ∈ CT.bag k → k = u₀ ∨ k = u₁ ∨ k = u₂ := by
          intro w hw012 hw3 k hwk
          by_contra hnot
          push Not at hnot
          obtain ⟨hk0, hk1, hk2⟩ := hnot
          -- Pick a bag i ∈ {u₀, u₁, u₂} containing w; the path from i to k MUST exit through u₂ → u₃!
          have hexit : ∀ i : CT.ι, (i = u₀ ∨ i = u₁ ∨ i = u₂) → w ∈ CT.bag i → False := by
            intro i hi hwi
            obtain ⟨q, hq, _⟩ := CT.isTree.existsUnique_path i k
            -- By induction on q, find the first step exiting {u₀, u₁, u₂}; it MUST be u₂ → u₃!
            have hstep : ∀ {a₁ a₂ : CT.ι} (r : CT.T.Walk a₁ a₂), r.IsPath →
                (a₁ = u₀ ∨ a₁ = u₁ ∨ a₁ = u₂) →
                (a₂ ≠ u₀ ∧ a₂ ≠ u₁ ∧ a₂ ≠ u₂) →
                u₃ ∈ r.support := by
              intro a₁ a₂ r
              induction r with
              | nil => rintro _ (rfl | rfl | rfl) ⟨h0, h1, h2⟩ <;> tauto
              | @cons x y z hxy r' ih =>
                intro hr hx hz
                by_cases hy : y = u₀ ∨ y = u₁ ∨ y = u₂
                · exact List.mem_cons_of_mem _ (ih hr.of_cons hy hz)
                · push Not at hy
                  rcases hx with rfl | rfl | rfl
                  · exact absurd (hleaf_u₀.2 y hxy) hy.2.1
                  · rcases hu₁_deg2 y hxy with rfl | rfl
                    · exact absurd rfl hy.1
                    · exact absurd rfl hy.2.2
                  · rcases hu₂_deg2 y hxy with rfl | rfl
                    · exact absurd rfl hy.2.1
                    · simp [Walk.support_cons]
            have hu3_in := hstep q hq hi ⟨hk0, hk1, hk2⟩
            exact hw3 (CT.running_intersection q hq u₃ hu3_in w hwi hwk)
          simp only [Finset.mem_union] at hw012
          rcases hw012 with (h0 | h1) | h2
          · exact hexit u₀ (Or.inl rfl) h0
          · exact hexit u₁ (Or.inr (Or.inl rfl)) h1
          · exact hexit u₂ (Or.inr (Or.inr rfl)) h2
        have hnbr_012 : ∀ w : V, w ∈ CT.bag u₀ ∪ CT.bag u₁ ∪ CT.bag u₂ → w ∉ CT.bag u₃ →
            ∀ z : V, G.Adj w z → z ∈ CT.bag u₀ ∨ z ∈ CT.bag u₁ ∨ z ∈ CT.bag u₂ := by
          intro w hw012 hw3 z hwz
          obtain ⟨k, hwk, hzk⟩ := exists_bag_of_adj CT hwz
          rcases honly_012 w hw012 hw3 k hwk with rfl | rfl | rfl
          · exact Or.inl hzk
          · exact Or.inr (Or.inl hzk)
          · exact Or.inr (Or.inr hzk)
        -- Pick s ∈ bag u₀ \ bag u₁, y₁ ∈ bag u₁ \ bag u₂, y₂ ∈ bag u₂ \ bag u₃!
        obtain ⟨s, hs⟩ := bag_sdiff_nonempty CT h01.ne
        obtain ⟨y₁, hy₁⟩ := bag_sdiff_nonempty CT h12.ne
        obtain ⟨y₂, hy₂⟩ := bag_sdiff_nonempty CT h23.ne
        have hs_simp := leaf_sdiff_simplicial CT hleaf_u₀ hs
        -- By master bound on (u₁, u₂, u₀): |bag u₀ ∩ bag u₂| > t + 1 > 3, so ≥ 4!
        have hm0 := leaf_child_master_bound ht1 hG CT h12 h01.symm h02 hchildren
        have h02_ge4 : 4 ≤ (CT.bag u₀ ∩ CT.bag u₂).card := by
          by_contra hlt4
          have : ((CT.bag u₀ ∩ CT.bag u₂).card : ℝ) ≤ 3 := by
            exact_mod_cast (by omega : (CT.bag u₀ ∩ CT.bag u₂).card ≤ 3)
          linarith
        -- Running intersection helpers along u₀ - u₁ - u₂ - u₃!
        have hp012 : (Walk.cons h01 (.cons h12 .nil)).IsPath := by
          rw [Walk.isPath_def]; simp [h01.ne, h02, h12.ne]
        have hp0123 : (Walk.cons h01 (.cons h12 (.cons h23 .nil))).IsPath := by
          rw [Walk.isPath_def]; simp [h01.ne, h02, h03, h12.ne, h13, h23.ne]
        have h02_sub_1 : CT.bag u₀ ∩ CT.bag u₂ ⊆ CT.bag u₁ := fun x hx =>
          CT.running_intersection _ hp012 u₁ (by simp [Walk.support_cons]) x
            (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
        have h03_sub_02 : CT.bag u₀ ∩ CT.bag u₃ ⊆ CT.bag u₀ ∩ CT.bag u₂ := fun x hx =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            CT.running_intersection _ hp0123 u₂ (by simp [Walk.support_cons]) x
              (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2⟩
        -- Split on whether 2 ≤ (CT.bag u₀ ∩ CT.bag u₃).card!
        by_cases h03_ge2 : 2 ≤ (CT.bag u₀ ∩ CT.bag u₃).card
        · -- Case A: Pick distinct u, v ∈ bag u₀ ∩ bag u₃ (⊆ bag u₀ ∩ bag u₁ ∩ bag u₂ ∩ bag u₃)!
          -- Then {s, y₁, y₂} ⊆ W(S), contradicting |W(S)| < t ≤ 3!
          have hne03 : (CT.bag u₀ ∩ CT.bag u₃).Nonempty := by rw [← Finset.card_pos]; omega
          obtain ⟨u, hu03⟩ := hne03
          have her03 : ((CT.bag u₀ ∩ CT.bag u₃).erase u).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hu03]; omega
          obtain ⟨v, hv_er⟩ := her03
          have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
          have hv03 : v ∈ CT.bag u₀ ∩ CT.bag u₃ := (Finset.mem_erase.mp hv_er).2
          have hu02 := h03_sub_02 hu03
          have hv02 := h03_sub_02 hv03
          have hu1 := h02_sub_1 hu02
          have hv1 := h02_sub_1 hv02
          have huK : u ∈ CT.bag u₀ ∩ CT.bag u₁ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu03).1, hu1⟩
          have hvK : v ∈ CT.bag u₀ ∩ CT.bag u₁ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv03).1, hv1⟩
          have hs_ne_u : s ≠ u := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ hu1)
          have hs_ne_v : s ≠ v := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ hv1)
          have hsu : G.Adj s u := (CT.bag_maxClique u₀).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp hu03).1 hs_ne_u
          have hsv : G.Adj s v := (CT.bag_maxClique u₀).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp hv03).1 hs_ne_v
          have huv_adj : G.Adj u v := (CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hu03).1 (Finset.mem_inter.mp hv03).1 huv
          have hcn := leaf_sep_common_nbrs_ge (by linarith) hG.1.1 CT hleaf_u₀ huK hvK huv
          obtain ⟨S, huS, hvS, hcn_sub, hsep, hc_gt1, hS_lt⟩ :=
            exists_critical_separator_of_common_nbrs (by linarith) hG huv_adj hcn
          have hW := card_W_lt_t ht1 hG.1.1 hs_simp hsu hsv huv huS hvS hcn_sub hsep hc_gt1 hS_lt
          dsimp only at hW
          -- Any w ∈ (bag u₀ ∪ bag u₁ ∪ bag u₂) \ bag u₃ belongs to W(S)!
          have hmemW : ∀ w : V, w ∈ CT.bag u₀ ∪ CT.bag u₁ ∪ CT.bag u₂ → w ∉ CT.bag u₃ →
              w ∈ {x ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj x d} := by
            intro w hw012 hw3
            have hwu : w ≠ u := fun h => hw3 (h ▸ (Finset.mem_inter.mp hu03).2)
            have hwv : w ≠ v := fun h => hw3 (h ▸ (Finset.mem_inter.mp hv03).2)
            have hwS : w ∈ S := by
              simp only [Finset.mem_union] at hw012
              rcases hw012 with (h0 | h1) | h2
              · exact hcn_sub ⟨(CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hu03).1 h0 hwu.symm,
                  (CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hv03).1 h0 hwv.symm⟩
              · exact hcn_sub ⟨(CT.bag_maxClique u₁).1 hu1 h1 hwu.symm,
                  (CT.bag_maxClique u₁).1 hv1 h1 hwv.symm⟩
              · exact hcn_sub ⟨(CT.bag_maxClique u₂).1 (Finset.mem_inter.mp hu02).2 h2 hwu.symm,
                  (CT.bag_maxClique u₂).1 (Finset.mem_inter.mp hv02).2 h2 hwv.symm⟩
            refine ⟨hwS, fun d hd hwd => ?_⟩
            have hdu : d ≠ u := fun h => hd.2 (Or.inl h)
            have hdv : d ≠ v := fun h => hd.2 (Or.inr h)
            rcases hnbr_012 w hw012 hw3 d hwd with hd0 | hd1 | hd2
            · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hu03).1 hd0 hdu.symm,
                (CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hv03).1 hd0 hdv.symm⟩)
            · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique u₁).1 hu1 hd1 hdu.symm,
                (CT.bag_maxClique u₁).1 hv1 hd1 hdv.symm⟩)
            · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique u₂).1 (Finset.mem_inter.mp hu02).2 hd2 hdu.symm,
                (CT.bag_maxClique u₂).1 (Finset.mem_inter.mp hv02).2 hd2 hdv.symm⟩)
          -- Verify s, y₁, y₂ are pairwise distinct and all in (bag u₀ ∪ bag u₁ ∪ bag u₂) \ bag u₃!
          have hs_not3 : s ∉ CT.bag u₃ := fun h => h03 (unique_bag_of_leaf_sdiff CT hleaf_u₀ hs u₃ h).symm
          have hy1_not3 : y₁ ∉ CT.bag u₃ := fun h => by
            have hp123 : (Walk.cons h12 (.cons h23 .nil)).IsPath := by
              rw [Walk.isPath_def]; simp [h12.ne, h13, h23.ne]
            exact (Finset.mem_sdiff.mp hy₁).2
              (CT.running_intersection _ hp123 u₂ (by simp [Walk.support_cons]) y₁ (Finset.mem_sdiff.mp hy₁).1 h)
          have hsy1 : s ≠ y₁ := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ (Finset.mem_sdiff.mp hy₁).1)
          have hsy2 : s ≠ y₂ := fun h =>
            h02 (unique_bag_of_leaf_sdiff CT hleaf_u₀ hs u₂ (h ▸ (Finset.mem_sdiff.mp hy₂).1)).symm
          have hy1y2 : y₁ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy₁).2 (h ▸ (Finset.mem_sdiff.mp hy₂).1)
          have hsub3 : (({s, y₁, y₂} : Finset V) : Set V) ⊆ {x ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj x d} := by
            intro x hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx | hx
            · subst x; exact hmemW s (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hs).1)) hs_not3
            · subst x; exact hmemW y₁ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hy₁).1)) hy1_not3
            · subst x; exact hmemW y₂ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hy₂).1) (Finset.mem_sdiff.mp hy₂).2
          have hcard3 : ({s, y₁, y₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hsy1, hsy2]), Finset.card_pair hy1y2]
          have hle3 : 3 ≤ {x ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj x d}.ncard := by
            have := Set.ncard_le_ncard hsub3 (Set.toFinite _)
            rw [Set.ncard_coe_finset, hcard3] at this
            exact this
          have h3_r : (3 : ℝ) ≤ ({x ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj x d}.ncard : ℝ) := by exact_mod_cast hle3
          linarith
        · -- Case B: (CT.bag u₀ ∩ CT.bag u₃).card ≤ 1!
          -- Pick distinct u, v ∈ CT.bag u₀ ∩ CT.bag u₂ covering CT.bag u₀ ∩ CT.bag u₃!
          have hex_uv : ∃ u v : V, u ∈ CT.bag u₀ ∩ CT.bag u₂ ∧ v ∈ CT.bag u₀ ∩ CT.bag u₂ ∧ u ≠ v ∧
              ∀ x ∈ CT.bag u₀ ∩ CT.bag u₃, x = u ∨ x = v := by
            by_cases hempty : (CT.bag u₀ ∩ CT.bag u₃).Nonempty
            · obtain ⟨u, hu⟩ := hempty
              have hu02 : u ∈ CT.bag u₀ ∩ CT.bag u₂ := h03_sub_02 hu
              have her : ((CT.bag u₀ ∩ CT.bag u₂).erase u).Nonempty := by
                rw [← Finset.card_pos, Finset.card_erase_of_mem hu02]; omega
              obtain ⟨v, hv⟩ := her
              refine ⟨u, v, hu02, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1.symm, fun x hx => ?_⟩
              left
              by_contra hxu
              have h2 : 2 ≤ (CT.bag u₀ ∩ CT.bag u₃).card := by
                have : ({x, u} : Finset V) ⊆ CT.bag u₀ ∩ CT.bag u₃ := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have := Finset.card_le_card this
                simpa [Finset.card_pair hxu] using this
              omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have hne1 : (CT.bag u₀ ∩ CT.bag u₂).Nonempty := by rw [← Finset.card_pos]; omega
              obtain ⟨u, hu02⟩ := hne1
              have her : ((CT.bag u₀ ∩ CT.bag u₂).erase u).Nonempty := by
                rw [← Finset.card_pos, Finset.card_erase_of_mem hu02]; omega
              obtain ⟨v, hv⟩ := her
              exact ⟨u, v, hu02, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1.symm,
                fun x hx => by rw [hempty] at hx; exact False.elim (Finset.notMem_empty x hx)⟩
          obtain ⟨u, v, hu02, hv02, huv, hcov⟩ := hex_uv
          have hu1 := h02_sub_1 hu02
          have hv1 := h02_sub_1 hv02
          have huK : u ∈ CT.bag u₀ ∩ CT.bag u₁ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu02).1, hu1⟩
          have hvK : v ∈ CT.bag u₀ ∩ CT.bag u₁ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv02).1, hv1⟩
          have hs_ne_u : s ≠ u := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ hu1)
          have hs_ne_v : s ≠ v := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ hv1)
          have hsu : G.Adj s u := (CT.bag_maxClique u₀).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp hu02).1 hs_ne_u
          have hsv : G.Adj s v := (CT.bag_maxClique u₀).1 (Finset.mem_sdiff.mp hs).1 (Finset.mem_inter.mp hv02).1 hs_ne_v
          have huv_adj : G.Adj u v := (CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hu02).1 (Finset.mem_inter.mp hv02).1 huv
          have hcn := leaf_sep_common_nbrs_ge (by linarith) hG.1.1 CT hleaf_u₀ huK hvK huv
          obtain ⟨S, huS, hvS, hcn_sub, hsep, hc_gt1, hS_lt⟩ :=
            exists_critical_separator_of_common_nbrs (by linarith) hG huv_adj hcn
          have hW := card_W_lt_t ht1 hG.1.1 hs_simp hsu hsv huv huS hvS hcn_sub hsep hc_gt1 hS_lt
          dsimp only at hW
          let A : Finset V := ((CT.bag u₀).erase u).erase v
          have hA_sub : (A : Set V) ⊆ {w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d} := by
            intro w hw
            simp only [A, Finset.mem_coe, Finset.mem_erase] at hw
            obtain ⟨hwv, hwu, hw0⟩ := hw
            have hwS : w ∈ S := hcn_sub ⟨(CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hu02).1 hw0 hwu.symm,
              (CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hv02).1 hw0 hwv.symm⟩
            have hw3 : w ∉ CT.bag u₃ := fun h => by
              rcases hcov w (Finset.mem_inter.mpr ⟨hw0, h⟩) with rfl | rfl
              · exact hwu rfl
              · exact hwv rfl
            refine ⟨hwS, fun d hd hwd => ?_⟩
            have hdu : d ≠ u := fun h => hd.2 (Or.inl h)
            have hdv : d ≠ v := fun h => hd.2 (Or.inr h)
            rcases hnbr_012 w (Finset.mem_union_left _ (Finset.mem_union_left _ hw0)) hw3 d hwd with hd0 | hd1 | hd2
            · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hu02).1 hd0 hdu.symm,
                (CT.bag_maxClique u₀).1 (Finset.mem_inter.mp hv02).1 hd0 hdv.symm⟩)
            · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique u₁).1 hu1 hd1 hdu.symm,
                (CT.bag_maxClique u₁).1 hv1 hd1 hdv.symm⟩)
            · exact hd.1 (hcn_sub ⟨(CT.bag_maxClique u₂).1 (Finset.mem_inter.mp hu02).2 hd2 hdu.symm,
                (CT.bag_maxClique u₂).1 (Finset.mem_inter.mp hv02).2 hd2 hdv.symm⟩)
          have hA_card : A.card + 2 = (CT.bag u₀).card := by
            have hu0 : u ∈ CT.bag u₀ := (Finset.mem_inter.mp hu02).1
            have hv0 : v ∈ (CT.bag u₀).erase u := Finset.mem_erase.mpr ⟨huv.symm, (Finset.mem_inter.mp hv02).1⟩
            have h1 : A.card + 1 = ((CT.bag u₀).erase u).card := Finset.card_erase_add_one hv0
            have h2 : ((CT.bag u₀).erase u).card + 1 = (CT.bag u₀).card := Finset.card_erase_add_one hu0
            omega
          have hle : A.card ≤ {w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d}.ncard := by
            have := Set.ncard_le_ncard hA_sub (Set.toFinite _)
            simpa [Set.ncard_coe_finset] using this
          have hbag_ge := leaf_bag_card_ge (by linarith) hG.1.1 CT hleaf_u₀
          have hA_r : (A.card : ℝ) + 2 = ((CT.bag u₀).card : ℝ) := by exact_mod_cast hA_card
          have hle_r : (A.card : ℝ) ≤ ({w ∈ S | ∀ d ∈ Sᶜ \ {u, v}, ¬ G.Adj w d}.ncard : ℝ) := by exact_mod_cast hle
          linarith
  -- Now apply `two_leaves_at_end` to BOTH ends of our longest path `p` (length ≥ 5)!
  cases p with
  | nil => simp at hd5
  | @cons _ q₁ _ h01 p1 =>
    cases p1 with
    | nil => simp at hd5
    | @cons _ q₂ _ h12 p2 =>
      cases p2 with
      | nil => simp at hd5
      | @cons _ q₃ _ h23 p3 =>
        obtain ⟨l₁, l₂, hl12, hl1_leaf, hl2_leaf, hl1_via, hl2_via⟩ :=
          two_leaves_at_end h01 h12 h23 p3 hp hmax
        -- Reverse p to get the other end!
        have hrev := hp.reverse
        have hrev_len : (Walk.cons h01 (.cons h12 (.cons h23 p3))).reverse.length ≥ 5 := by
          rw [Walk.length_reverse]; exact hd5
        have hmax_rev : ∀ (x y : CT.ι) (q : CT.T.Walk x y), q.IsPath →
            q.length ≤ (Walk.cons h01 (.cons h12 (.cons h23 p3))).reverse.length := fun x y q hq => by
          rw [Walk.length_reverse]; exact hmax x y q hq
        cases hpr : (Walk.cons h01 (.cons h12 (.cons h23 p3))).reverse with
        | nil => rw [hpr] at hrev_len; simp at hrev_len
        | @cons _ r₁ _ hr01 pr1 =>
          cases pr1 with
          | nil => rw [hpr] at hrev_len; simp at hrev_len
          | @cons _ r₂ _ hr12 pr2 =>
            cases pr2 with
            | nil => rw [hpr] at hrev_len; simp at hrev_len
            | @cons _ r₃ _ hr23 pr3 =>
              rw [hpr] at hrev hmax_rev
              obtain ⟨l₃, l₄, hl34, hl3_leaf, hl4_leaf, hl3_via, hl4_via⟩ :=
                two_leaves_at_end hr01 hr12 hr23 pr3 hrev hmax_rev
              -- Prove {l₁, l₂} is disjoint from {l₃, l₄}!
              have hdisj_ends : ∀ z : CT.ι,
                  (∀ q : CT.T.Walk q₃ z, q.IsPath → q₂ ∈ q.support) →
                  (∀ q : CT.T.Walk r₃ z, q.IsPath → r₂ ∈ q.support) → False := by
                intro z hz_left hz_right
                have hsupp_rev : (Walk.cons hr01 (.cons hr12 (.cons hr23 pr3))).support =
                    (Walk.cons h01 (.cons h12 (.cons h23 p3))).support.reverse := by
                  rw [← hpr, Walk.support_reverse]
                have hlen_p3 : 2 ≤ p3.length := by simp at hd5; omega
                -- r₂ appears in p3.support (at index p3.support.length - 3)
                have hr2_in_p3 : r₂ ∈ p3.support := by
                  have h1 : (a :: q₁ :: q₂ :: p3.support).reverse[2]? = some r₂ := by
                    change (Walk.cons h01 (.cons h12 (.cons h23 p3))).support.reverse[2]? = some r₂
                    rw [← hsupp_rev]; rfl
                  rw [List.getElem?_eq_getElem (by simp [Walk.length_support]),
                      List.getElem_reverse, ← List.getElem?_eq_getElem] at h1
                  have hidx : (a :: q₁ :: q₂ :: p3.support).length - 1 - 2 = (p3.support.length - 3) + 3 := by
                    simp [Walk.length_support]; omega
                  rw [hidx] at h1
                  have h2 : p3.support[p3.support.length - 3]? = some r₂ := by
                    simpa only [List.getElem?_cons_succ] using h1
                  exact List.mem_of_getElem? h2
                -- Take path from q₃ to r₂ inside p3:
                have hpath_q3_r2 : (p3.takeUntil r₂ hr2_in_p3).IsPath :=
                  hp.of_cons.of_cons.of_cons.takeUntil hr2_in_p3
                -- Note q₂ ∉ p3.support (since hp.support_nodup)!
                have hq2_not_p3 : q₂ ∉ p3.support := by
                  have hnd := hp.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
                  exact hnd.2.2.1
                have hq2_not_sub : q₂ ∉ (p3.takeUntil r₂ hr2_in_p3).support := fun h =>
                  hq2_not_p3 (support_takeUntil_sub p3 hr2_in_p3 h)
                have hP1_path : (Walk.cons h23 (p3.takeUntil r₂ hr2_in_p3)).IsPath :=
                  isPath_cons_of_ne_snd CT.isTree.isAcyclic h23 hpath_q3_r2 hq2_not_sub
                -- Note r₃ lies on P1 = q₂ - q₃ - ... - r₂!
                have hr3_in_P1 : r₃ ∈ (Walk.cons h23 (p3.takeUntil r₂ hr2_in_p3)).support := by
                  by_contra hr3_not
                  have hcat := hP1_path.concat hr3_not hr23
                  have hpr3_path : pr3.IsPath := hrev.of_cons.of_cons.of_cons
                  have hr2_not_pr3 : r₂ ∉ pr3.support := by
                    have hnd := hrev.support_nodup
                    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
                    exact hnd.2.2.1
                  have hq2_in_pr3 : q₂ ∈ pr3.support := by
                    have h1 : (b :: r₁ :: r₂ :: pr3.support)[p3.length + 1]? = some q₂ := by
                      change (Walk.cons hr01 (.cons hr12 (.cons hr23 pr3))).support[p3.length + 1]? = some q₂
                      rw [hsupp_rev]
                      change (a :: q₁ :: q₂ :: p3.support).reverse[p3.length + 1]? = some q₂
                      rw [List.getElem?_eq_getElem (by simp [Walk.length_support]),
                          List.getElem_reverse, ← List.getElem?_eq_getElem]
                      have hidx : (a :: q₁ :: q₂ :: p3.support).length - 1 - (p3.length + 1) = 2 := by
                        simp [Walk.length_support]
                      rw [hidx]; rfl
                    have hadd : p3.length + 1 = (p3.length - 2) + 3 := by omega
                    rw [hadd] at h1
                    have h2 : pr3.support[p3.length - 2]? = some q₂ := by
                      simpa only [List.getElem?_cons_succ] using h1
                    exact List.mem_of_getElem? h2
                  have hpath_r3_q2 := (hpr3_path.takeUntil hq2_in_pr3).reverse
                  have heq := CT.isTree.existsUnique_path q₂ r₃ |>.unique hcat hpath_r3_q2
                  have hr2_in_cat : r₂ ∈ ((Walk.cons h23 (p3.takeUntil r₂ hr2_in_p3)).concat hr23).support := by
                    simp [Walk.support_concat, Walk.end_mem_support]
                  rw [heq, Walk.support_reverse, List.mem_reverse] at hr2_in_cat
                  exact hr2_not_pr3 (support_takeUntil_sub pr3 hq2_in_pr3 hr2_in_cat)
                -- NOW we have hP1_path : path q₂ → r₂ containing q₃ AND r₃!
                obtain ⟨Pq, hPq, _⟩ := CT.isTree.existsUnique_path q₂ z
                obtain ⟨Pr, hPr, _⟩ := CT.isTree.existsUnique_path r₂ z
                -- Since hz_left says path (q₃ → z) contains q₂, we have q₃ ∉ Pq.support!
                have hq3_not_Pq : q₃ ∉ Pq.support := by
                  obtain ⟨P3, hP3, _⟩ := CT.isTree.existsUnique_path q₃ z
                  have hq2_in : q₂ ∈ P3.reverse.support := by
                    rw [Walk.support_reverse, List.mem_reverse]; exact hz_left P3 hP3
                  have h := CT.isTree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
                    hP3.reverse hPq.reverse h23.symm hq2_in
                  simpa [Walk.support_reverse] using h
                -- Similarly, since hz_right says path (r₃ → z) contains r₂, we have r₃ ∉ Pr.support!
                have hr3_not_Pr : r₃ ∉ Pr.support := by
                  obtain ⟨R3, hR3, _⟩ := CT.isTree.existsUnique_path r₃ z
                  have hr2_in : r₂ ∈ R3.reverse.support := by
                    rw [Walk.support_reverse, List.mem_reverse]; exact hz_right R3 hR3
                  have h := CT.isTree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
                    hR3.reverse hPr.reverse hr23.symm hr2_in
                  simpa [Walk.support_reverse] using h
                have hdisj_P1_Pq : ∀ x ∈ (p3.takeUntil r₂ hr2_in_p3).support, x ∉ Pq.support := by
                  intro x hx1 hx2
                  have hpa : (Walk.cons h23 ((p3.takeUntil r₂ hr2_in_p3).takeUntil x hx1)).IsPath :=
                    isPath_cons_of_ne_snd CT.isTree.isAcyclic h23 (hpath_q3_r2.takeUntil hx1)
                      (fun h => hq2_not_sub (support_takeUntil_sub _ hx1 h))
                  have hpb : (Pq.takeUntil x hx2).IsPath := hPq.takeUntil hx2
                  have heq := CT.isTree.existsUnique_path q₂ x |>.unique hpa hpb
                  have hq3_in : q₃ ∈ (Pq.takeUntil x hx2).support := by
                    rw [← heq]; simp [Walk.support_cons]
                  exact hq3_not_Pq (support_takeUntil_sub Pq hx2 hq3_in)
                -- Therefore `P1.reverse.append Pq` IS A PATH from r₂ to z!!
                have hpath_r2_z : ((Walk.cons h23 (p3.takeUntil r₂ hr2_in_p3)).reverse.append Pq).IsPath := by
                  rw [Walk.isPath_def, Walk.support_append]
                  have hnd1 := hP1_path.reverse.support_nodup
                  have hnd2 := hPq.support_nodup.tail
                  rw [List.nodup_append]
                  refine ⟨hnd1, hnd2, ?_⟩
                  intro x hx1 y hy2 hxy
                  subst hxy
                  rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hx1
                  rcases hx1 with rfl | hx1
                  · cases Pq with
                    | nil => simp at hy2
                    | @cons _ d _ h2d Pq' =>
                      have hnd := hPq.support_nodup
                      rw [Walk.support_cons, List.nodup_cons] at hnd
                      exact hnd.1 hy2
                  · exact hdisj_P1_Pq x hx1 (List.mem_of_mem_tail hy2)
                -- By uniqueness of path from r₂ to z, Pr = P1.reverse.append Pq!
                have hPr_eq := CT.isTree.existsUnique_path r₂ z |>.unique hPr hpath_r2_z
                -- Therefore r₃ ∈ Pr.support (since r₃ ∈ P1.support)! Contradicts hr3_not_Pr!!
                have hr3_in_Pr : r₃ ∈ Pr.support := by
                  rw [hPr_eq]
                  exact support_append_left _ _ (by rw [Walk.support_reverse, List.mem_reverse]; exact hr3_in_P1)
                exact hr3_not_Pr hr3_in_Pr
              -- Hence l₁, l₂, l₃, l₄ are 4 PAIRWISE DISTINCT leaves of CT!
              have hl13 : l₁ ≠ l₃ := fun h => hdisj_ends l₁ hl1_via (h ▸ hl3_via)
              have hl14 : l₁ ≠ l₄ := fun h => hdisj_ends l₁ hl1_via (h ▸ hl4_via)
              have hl23 : l₂ ≠ l₃ := fun h => hdisj_ends l₂ hl2_via (h ▸ hl3_via)
              have hl24 : l₂ ≠ l₄ := fun h => hdisj_ends l₂ hl2_via (h ▸ hl4_via)
              let L4 : Finset CT.ι := {l₁, l₂, l₃, l₄}
              have hL4_card : L4.card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hl12, hl13, hl14]),
                  Finset.card_insert_of_notMem (by simp [hl23, hl24]),
                  Finset.card_pair hl34]
              have hL4_leaf : ∀ x ∈ L4, CT.IsLeaf x := by
                intro x hx
                simp only [L4, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              -- Each leaf bag has card ≥ 6 (since 2t + 1 > 5)!
              have hbag_ge6 : ∀ x ∈ L4, 6 ≤ (CT.bag x).card := by
                intro x hx
                obtain ⟨jx, hxj⟩ := hL4_leaf x hx
                have hge := leaf_bag_card_ge (by linarith) hG.1.1 CT hxj
                by_contra hlt6
                have : ((CT.bag x).card : ℝ) ≤ 5 := by exact_mod_cast (by omega : (CT.bag x).card ≤ 5)
                linarith
              have hdisj4 : Set.PairwiseDisjoint (L4 : Set CT.ι) CT.bag := by
                intro x hx y hy hxy
                obtain ⟨jx, hxj⟩ := hL4_leaf x hx
                obtain ⟨jy, hyj⟩ := hL4_leaf y hy
                exact disjoint_of_leaves ht1 hG CT hxj hyj hxy
              have hsum4 : 24 ≤ (L4.biUnion CT.bag).card := by
                rw [Finset.card_biUnion hdisj4]
                calc 24 = ∑ _x ∈ L4, 6 := by simp [hL4_card]
                  _ ≤ ∑ x ∈ L4, (CT.bag x).card := Finset.sum_le_sum hbag_ge6
              exact hsum4.trans (Finset.card_le_univ _)

end MainTheorems

end ChordalToughness
