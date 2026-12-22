import ChordalToughness.Defs

/-!
# Core Toughness and Structural Obstruction Lemmas

This file proves the general structural lemmas for minimally $t$-tough graphs with $t > 1$
containing simplicial vertices:
1. Basic connectivity and separator lower bounds (`connected_of_isMinimallyTough`,
   `card_ge_two_mul_t_of_separator`).
2. Component-counting lemma for closed disjoint subsets (`numComponents_ge_sum_of_closed`).
3. Edge-deletion critical separator lemma without Menger's theorem
   (`exists_critical_separator_of_common_nbrs`).
4. **Isolated-$K_2$ Lemma** (`isolated_K2_lemma`): for any simplicial vertex `s` and adjacent
   neighbors `u, v ∈ N(s)` with `|N(u) ∩ N(v)| ≥ 2t`, any critical separator `S` of `uv`
   isolates `{u, v}` as a connected component of `G - S`.
5. **$W(S)$ Cardinality Bound** (`card_W_lt_t`): the vertices of `S` with no neighbor in
   `D = V \ (S ∪ {u, v})` satisfy `|W(S)| < t`.
6. **Outside-Neighborhood Escape Lemma** (`outside_closed_nbr_escape`): every vertex in
   `S \ N[s]` has a neighbor in `D`.
7. **Simplicial-Neighbor Obstruction Theorem** (`simplicial_neighbor_obstruction`): no
   non-adjacent simplicial vertex `s₂` can share a neighbor with a simplicial vertex `s₁`
   whose neighborhood separator has local common-neighbor count `≥ 2t`.
-/

namespace ChordalToughness

open SimpleGraph Set

variable {V : Type*} [Fintype V]

section BasicToughness

lemma not_isTough_top_iff {G : SimpleGraph V} {t : ℝ} :
    G = ⊤ → IsTough G t := by
  rintro rfl S hS
  exfalso
  have hsub : Subsingleton ((⊤ : SimpleGraph V).induce Sᶜ).ConnectedComponent := by
    refine ⟨fun c d => ?_⟩
    induction c using ConnectedComponent.ind with | _ v =>
    induction d using ConnectedComponent.ind with | _ w =>
    by_cases hvw : v = w
    · rw [hvw]
    · exact ConnectedComponent.sound
        (Adj.reachable (by simpa [Subtype.ext_iff] using hvw))
  have hle : numComponents (⊤ : SimpleGraph V) S ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

lemma ne_top_of_hasToughness {G : SimpleGraph V} {t : ℝ} (h : HasToughness G t) :
    G ≠ ⊤ := by
  intro htop
  exact h.2 (t + 1) (lt_add_one t) (not_isTough_top_iff htop)

lemma exists_nonadj_of_hasToughness {G : SimpleGraph V} {t : ℝ} (h : HasToughness G t) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra hall
  push Not at hall
  apply ne_top_of_hasToughness h
  ext u v
  simp only [top_adj]
  exact ⟨fun huv => huv.ne, fun hne => hall u v hne⟩

lemma nonempty_of_hasToughness {G : SimpleGraph V} {t : ℝ} (h : HasToughness G t) :
    Nonempty V := by
  obtain ⟨u, _, _, _⟩ := exists_nonadj_of_hasToughness h
  exact ⟨u⟩

lemma card_connectedComponent_congr {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) :
    Nat.card G₁.ConnectedComponent = Nat.card G₂.ConnectedComponent := by
  apply Nat.card_congr
  refine
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun c => by
        induction c using ConnectedComponent.ind with | _ v =>
        simp [ConnectedComponent.map_mk]
      right_inv := fun c => by
        induction c using ConnectedComponent.ind with | _ v =>
        simp [ConnectedComponent.map_mk] }

lemma numComponents_empty_eq (G : SimpleGraph V) :
    numComponents G ∅ = Nat.card G.ConnectedComponent := by
  unfold numComponents
  have e : (G.induce (∅ : Set V)ᶜ) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by simp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact card_connectedComponent_congr e

lemma connected_of_isTough_pos {G : SimpleGraph V} {t : ℝ}
    (ht : 0 < t) (hG : IsTough G t) [Nonempty V] : G.Connected := by
  by_contra hnc
  have hcard : 1 < Nat.card G.ConnectedComponent := by
    by_contra hle
    push Not at hle
    have hsub : Subsingleton G.ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp hle
    apply hnc
    refine ⟨fun u v => ?_⟩
    exact ConnectedComponent.exact (Subsingleton.elim _ _)
  have hsep : 1 < numComponents G ∅ := by rwa [numComponents_empty_eq]
  have hle := hG ∅ hsep
  simp only [ncard_empty, Nat.cast_zero] at hle
  have hpos : (0 : ℝ) < t * (numComponents G ∅ : ℝ) := by
    apply mul_pos ht
    exact_mod_cast (by omega : 0 < numComponents G ∅)
  linarith

omit [Fintype V] in
lemma card_ge_two_mul_t_of_separator {G : SimpleGraph V} {t : ℝ}
    (ht : 0 ≤ t) (hG : IsTough G t) {S : Set V} (hS : 1 < numComponents G S) :
    2 * t ≤ (S.ncard : ℝ) := by
  have h1 := hG S hS
  have h2 : (2 : ℝ) ≤ (numComponents G S : ℝ) := by exact_mod_cast hS
  nlinarith

end BasicToughness

section ComponentCounting

/-- A subset `A ⊆ Sᶜ` is closed in `G - S` if no edge of `G` connects `A` to `Sᶜ \ A`. -/
def IsClosedIn (G : SimpleGraph V) (S A : Set V) : Prop :=
  A ⊆ Sᶜ ∧ ∀ x ∈ A, ∀ y ∈ Sᶜ, G.Adj x y → y ∈ A

lemma walk_stays_in_closed {G : SimpleGraph V} {S A : Set V}
    (hA : IsClosedIn G S A) {x y : ↑Sᶜ} (p : (G.induce Sᶜ).Walk x y)
    (hx : x.1 ∈ A) : y.1 ∈ A := by
  induction p with
  | nil => exact hx
  | @cons a b c hadj _ ih => exact ih (hA.2 a.1 hx b.1 b.2 hadj)

lemma reachable_stays_in_closed {G : SimpleGraph V} {S A : Set V}
    (hA : IsClosedIn G S A) {x y : ↑Sᶜ} (hr : (G.induce Sᶜ).Reachable x y)
    (hx : x.1 ∈ A) : y.1 ∈ A := by
  obtain ⟨p⟩ := hr
  exact walk_stays_in_closed hA p hx

/-- If `A` is closed in `G - S`, the canonical inclusion of connected components of `G[A]`
into connected components of `G - S` is injective, and its image lies in components
meeting `A`. -/
noncomputable def compMapOfClosed {G : SimpleGraph V} {S A : Set V} (hA : IsClosedIn G S A) :
    (G.induce A).ConnectedComponent → (G.induce Sᶜ).ConnectedComponent :=
  ConnectedComponent.map
    ({ toFun := fun x => ⟨x.1, hA.1 x.2⟩
       map_rel' := fun hadj => hadj } : (G.induce A) →g (G.induce Sᶜ))

lemma compMapOfClosed_injective {G : SimpleGraph V} {S A : Set V} (hA : IsClosedIn G S A) :
    Function.Injective (compMapOfClosed hA) := by
  intro c₁ c₂ heq
  induction c₁ using ConnectedComponent.ind with | _ x =>
  induction c₂ using ConnectedComponent.ind with | _ y =>
  simp only [compMapOfClosed, ConnectedComponent.map_mk] at heq
  have hr := ConnectedComponent.exact heq
  obtain ⟨p⟩ := hr
  apply ConnectedComponent.sound
  have lift : ∀ {u v : ↑Sᶜ} (q : (G.induce Sᶜ).Walk u v) (hu : u.1 ∈ A),
      (G.induce A).Reachable ⟨u.1, hu⟩ ⟨v.1, walk_stays_in_closed hA q hu⟩ := by
    intro u v q hu
    induction q with
    | nil => exact Reachable.refl _
    | @cons a b c hab q' ih =>
      have hb : b.1 ∈ A := hA.2 a.1 hu b.1 b.2 hab
      exact (Adj.reachable (show (G.induce A).Adj ⟨a.1, hu⟩ ⟨b.1, hb⟩ from hab)).trans (ih hb)
  exact lift p x.2

lemma compMapOfClosed_mem {G : SimpleGraph V} {S A : Set V} (hA : IsClosedIn G S A)
    (c : (G.induce A).ConnectedComponent) {z : ↑Sᶜ}
    (hz : (G.induce Sᶜ).connectedComponentMk z = compMapOfClosed hA c) :
    z.1 ∈ A := by
  induction c using ConnectedComponent.ind with | _ x =>
  simp only [compMapOfClosed, ConnectedComponent.map_mk] at hz
  have hr := ConnectedComponent.exact hz.symm
  exact reachable_stays_in_closed hA hr x.2

/-- If `A` and `B` are disjoint closed subsets of `G - S`, their component images are disjoint. -/
lemma compMapOfClosed_disjoint {G : SimpleGraph V} {S A B : Set V}
    (hA : IsClosedIn G S A) (hB : IsClosedIn G S B) (hdisj : Disjoint A B) :
    Disjoint (Set.range (compMapOfClosed hA)) (Set.range (compMapOfClosed hB)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨c₁, rfl⟩ ⟨c₂, heq⟩
  induction c₁ using ConnectedComponent.ind with | _ x =>
  have hxB : x.1 ∈ B :=
    compMapOfClosed_mem hB c₂ (by simpa [compMapOfClosed, ConnectedComponent.map_mk] using heq.symm)
  exact Set.disjoint_left.mp hdisj x.2 hxB

/-- General component-counting lower bound: if `P : ι → Set V` is a finite family of pairwise
disjoint closed subsets of `G - S`, then `numComponents G S` is at least the sum of the
component counts of `G[P i]`. -/
lemma numComponents_ge_sum_of_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {S : Set V} {P : ι → Set V}
    (hclosed : ∀ i, IsClosedIn G S (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j)) :
    (∑ i : ι, Nat.card (G.induce (P i)).ConnectedComponent) ≤ numComponents G S := by
  classical
  let f : (Σ i : ι, (G.induce (P i)).ConnectedComponent) → (G.induce Sᶜ).ConnectedComponent :=
    fun ⟨i, c⟩ => compMapOfClosed (hclosed i) c
  have hf : Function.Injective f := by
    rintro ⟨i, c₁⟩ ⟨j, c₂⟩ heq
    by_cases hij : i = j
    · subst hij
      exact congrArg (Sigma.mk i) (compMapOfClosed_injective (hclosed i) heq)
    · exfalso
      have hd := compMapOfClosed_disjoint (hclosed i) (hclosed j) (hdisj hij)
      exact Set.disjoint_left.mp hd ⟨c₁, rfl⟩ ⟨c₂, heq.symm⟩
  have hle : Nat.card (Σ i : ι, (G.induce (P i)).ConnectedComponent) ≤
      Nat.card (G.induce Sᶜ).ConnectedComponent :=
    Nat.card_le_card_of_injective f hf
  simpa [numComponents, Nat.card_sigma] using hle

/-- Component-counting upper bound: if `Sᶜ ⊆ ⋃ i, P i` and each `P i` is a clique in `G`,
then `numComponents G S ≤ Fintype.card ι` (even better, at most the number of nonempty pieces). -/
lemma numComponents_le_of_clique_cover {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {S : Set V} {P : ι → Set V}
    (hcov : ∀ x ∈ Sᶜ, ∃ i, x ∈ P i)
    (hclique : ∀ i, G.IsClique (P i)) :
    numComponents G S ≤ Fintype.card ι := by
  classical
  have hchoose : ∀ c : (G.induce Sᶜ).ConnectedComponent, ∃ i : ι, ∃ x : ↑Sᶜ,
      x.1 ∈ P i ∧ (G.induce Sᶜ).connectedComponentMk x = c := by
    intro c
    induction c using ConnectedComponent.ind with | _ x =>
    obtain ⟨i, hi⟩ := hcov x.1 x.2
    exact ⟨i, x, hi, rfl⟩
  choose g hg using hchoose
  have hinj : Function.Injective g := by
    intro c₁ c₂ heq
    obtain ⟨x₁, hx₁, rfl⟩ := hg c₁
    obtain ⟨x₂, hx₂, rfl⟩ := hg c₂
    rw [heq] at hx₁
    by_cases hxx : x₁ = x₂
    · rw [hxx]
    · apply ConnectedComponent.sound
      apply Adj.reachable
      exact hclique (g _) hx₁ hx₂ (fun h => hxx (Subtype.ext h))
  simpa [numComponents, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective g hinj

lemma card_connectedComponent_pos_of_nonempty {G : SimpleGraph V} {A : Set V}
    (hA : A.Nonempty) : 1 ≤ Nat.card (G.induce A).ConnectedComponent := by
  obtain ⟨x, hx⟩ := hA
  have : Nonempty (G.induce A).ConnectedComponent :=
    ⟨(G.induce A).connectedComponentMk ⟨x, hx⟩⟩
  exact Nat.card_pos

/-- Exact component count for a partition of `Sᶜ` into two closed disjoint subsets `A` and `B`. -/
lemma numComponents_eq_add_of_closed_partition {G : SimpleGraph V} {S A B : Set V}
    (hA : IsClosedIn G S A) (hB : IsClosedIn G S B)
    (hdisj : Disjoint A B) (hun : A ∪ B = Sᶜ) :
    numComponents G S =
      Nat.card (G.induce A).ConnectedComponent + Nat.card (G.induce B).ConnectedComponent := by
  classical
  let f : (G.induce A).ConnectedComponent ⊕ (G.induce B).ConnectedComponent →
      (G.induce Sᶜ).ConnectedComponent :=
    Sum.elim (compMapOfClosed hA) (compMapOfClosed hB)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (c₁ | c₁) (c₂ | c₂) h
      · exact congrArg Sum.inl (compMapOfClosed_injective hA h)
      · exfalso
        exact Set.disjoint_left.mp (compMapOfClosed_disjoint hA hB hdisj) ⟨c₁, rfl⟩ ⟨c₂, h.symm⟩
      · exfalso
        exact Set.disjoint_left.mp (compMapOfClosed_disjoint hA hB hdisj) ⟨c₂, h.symm⟩ ⟨c₁, rfl⟩
      · exact congrArg Sum.inr (compMapOfClosed_injective hB h)
    · intro c
      induction c using ConnectedComponent.ind with | _ x =>
      have hx : x.1 ∈ A ∪ B := by rw [hun]; exact x.2
      rcases hx with hxA | hxB
      · exact ⟨Sum.inl ((G.induce A).connectedComponentMk ⟨x.1, hxA⟩), by
          simp [f, compMapOfClosed, ConnectedComponent.map_mk]
          exact Reachable.refl _⟩
      · exact ⟨Sum.inr ((G.induce B).connectedComponentMk ⟨x.1, hxB⟩), by
          simp [f, compMapOfClosed, ConnectedComponent.map_mk]
          exact Reachable.refl _⟩
  rw [numComponents, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum]

end ComponentCounting

section EdgeDeletion

/-- Deleting one edge `e = s(u, v)` from `G` increases `numComponents G S` by at most `1`,
and if `u, v ∉ S` are separated in `(G - e) - S`, then `numComponents (G - e) S = numComponents G S + 1`,
and the component of `u` and `v` in `G - S` is precisely `C_u ∪ C_v`. -/
lemma deleteEdge_components_split {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {S : Set V} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ)
    (hsep : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    let G' := G.deleteEdges {s(u, v)}
    let Cu : Set V := {x | ∃ hx : x ∈ Sᶜ, (G'.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
    let Cv : Set V := {x | ∃ hx : x ∈ Sᶜ, (G'.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩}
    let D : Set V := Sᶜ \ (Cu ∪ Cv)
    u ∈ Cu ∧ v ∈ Cv ∧
    Disjoint Cu Cv ∧
    IsClosedIn G S (Cu ∪ Cv) ∧
    IsClosedIn G S D ∧
    IsClosedIn G' S Cu ∧
    IsClosedIn G' S Cv ∧
    IsClosedIn G' S D ∧
    Nat.card (G.induce (Cu ∪ Cv)).ConnectedComponent = 1 ∧
    numComponents G S = Nat.card (G.induce D).ConnectedComponent + 1 ∧
    numComponents G' S = numComponents G S + 1 := by
  intro G' Cu Cv D
  have huCu : u ∈ Cu := ⟨hu, Reachable.refl _⟩
  have hvCv : v ∈ Cv := ⟨hv, Reachable.refl _⟩
  have hCu_sub : Cu ⊆ Sᶜ := fun _ ⟨hx, _⟩ => hx
  have hCv_sub : Cv ⊆ Sᶜ := fun _ ⟨hx, _⟩ => hx
  have hD_sub : D ⊆ Sᶜ := sdiff_subset
  have hdisj_uv : Disjoint Cu Cv := by
    rw [Set.disjoint_left]
    rintro x ⟨hx, hux⟩ ⟨_, hvx⟩
    exact hsep (hux.trans hvx.symm)
  have hCu_cl' : IsClosedIn G' S Cu := by
    refine ⟨hCu_sub, fun x ⟨hx, hux⟩ y hy hxy => ⟨hy, hux.trans (Adj.reachable hxy)⟩⟩
  have hCv_cl' : IsClosedIn G' S Cv := by
    refine ⟨hCv_sub, fun x ⟨hx, hvx⟩ y hy hxy => ⟨hy, hvx.trans (Adj.reachable hxy)⟩⟩
  have hD_cl' : IsClosedIn G' S D := by
    refine ⟨hD_sub, fun x ⟨hx, hxn⟩ y hy hxy => ⟨hy, fun hyu => hxn ?_⟩⟩
    rcases hyu with ⟨_, huy⟩ | ⟨_, hvy⟩
    · exact Or.inl ⟨hx, huy.trans (Adj.reachable hxy.symm)⟩
    · exact Or.inr ⟨hx, hvy.trans (Adj.reachable hxy.symm)⟩
  have hadj_G_of_not_uv : ∀ x y : V, G.Adj x y → (¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u)) → G'.Adj x y := by
    intro x y hxy hne
    rw [deleteEdges_adj]
    refine ⟨hxy, ?_⟩
    simp only [mem_singleton_iff, Sym2.eq_iff]
    tauto
  have hD_cl : IsClosedIn G S D := by
    refine ⟨hD_sub, fun x hxD y hy hxy => ?_⟩
    have hx_ne_u : x ≠ u := fun h => hxD.2 (Or.inl (h ▸ huCu))
    have hx_ne_v : x ≠ v := fun h => hxD.2 (Or.inr (h ▸ hvCv))
    have hxy' : G'.Adj x y := hadj_G_of_not_uv x y hxy ⟨fun h => hx_ne_u h.1, fun h => hx_ne_v h.1⟩
    exact hD_cl'.2 x hxD y hy hxy'
  have hCuv_cl : IsClosedIn G S (Cu ∪ Cv) := by
    refine ⟨union_subset hCu_sub hCv_sub, fun x hx y hy hxy => ?_⟩
    by_contra hyn
    have hyD : y ∈ D := ⟨hy, hyn⟩
    have hxD := hD_cl.2 y hyD x (union_subset hCu_sub hCv_sub hx) hxy.symm
    exact hxD.2 hx
  have hCuv_conn : Nat.card (G.induce (Cu ∪ Cv)).ConnectedComponent = 1 := by
    have : Nonempty (G.induce (Cu ∪ Cv)).ConnectedComponent :=
      ⟨(G.induce (Cu ∪ Cv)).connectedComponentMk ⟨u, Or.inl huCu⟩⟩
    have hsub : Subsingleton (G.induce (Cu ∪ Cv)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      have lift' : ∀ {A : Set V} (hA' : IsClosedIn G' S A) (hAs : A ⊆ Cu ∪ Cv)
          {a b : ↑Sᶜ} (q : (G'.induce Sᶜ).Walk a b) (ha : a.1 ∈ A),
          (G.induce (Cu ∪ Cv)).Reachable ⟨a.1, hAs ha⟩ ⟨b.1, hAs (walk_stays_in_closed hA' q ha)⟩ := by
        intro A hA' hAs a b q ha
        induction q with
        | nil => exact Reachable.refl _
        | @cons p r s hpr q' ih =>
          have hr : r.1 ∈ A := hA'.2 p.1 ha r.1 r.2 hpr
          exact (Adj.reachable (show (G.induce (Cu ∪ Cv)).Adj ⟨p.1, hAs ha⟩ ⟨r.1, hAs hr⟩ from hpr.1)).trans (ih hr)
      have reach_u : ∀ x : ↑(Cu ∪ Cv),
          (G.induce (Cu ∪ Cv)).Reachable ⟨u, Or.inl huCu⟩ x := by
        intro ⟨x, hx⟩
        rcases hx with ⟨hxS, ⟨q⟩⟩ | ⟨hxS, ⟨q⟩⟩
        · exact lift' hCu_cl' subset_union_left q huCu
        · have huv_r : (G.induce (Cu ∪ Cv)).Reachable ⟨u, Or.inl huCu⟩ ⟨v, Or.inr hvCv⟩ :=
            Adj.reachable huv
          exact huv_r.trans (lift' hCv_cl' subset_union_right q hvCv)
      induction c₁ using ConnectedComponent.ind with | _ x =>
      induction c₂ using ConnectedComponent.ind with | _ y =>
      exact ConnectedComponent.sound ((reach_u x).symm.trans (reach_u y))
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
  have hCu_conn' : Nat.card (G'.induce Cu).ConnectedComponent = 1 := by
    have : Nonempty (G'.induce Cu).ConnectedComponent :=
      ⟨(G'.induce Cu).connectedComponentMk ⟨u, huCu⟩⟩
    have hsub : Subsingleton (G'.induce Cu).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      have reach_u : ∀ x : ↑Cu, (G'.induce Cu).Reachable ⟨u, huCu⟩ x := by
        intro ⟨x, hxS, ⟨q⟩⟩
        have lift : ∀ {a b : ↑Sᶜ} (r : (G'.induce Sᶜ).Walk a b) (ha : a.1 ∈ Cu),
            (G'.induce Cu).Reachable ⟨a.1, ha⟩ ⟨b.1, walk_stays_in_closed hCu_cl' r ha⟩ := by
          intro a b r ha
          induction r with
          | nil => exact Reachable.refl _
          | @cons p q' s hpq r' ih =>
            have hq : q'.1 ∈ Cu := hCu_cl'.2 p.1 ha q'.1 q'.2 hpq
            exact (Adj.reachable (show (G'.induce Cu).Adj ⟨p.1, ha⟩ ⟨q'.1, hq⟩ from hpq)).trans (ih hq)
        exact lift q huCu
      induction c₁ using ConnectedComponent.ind with | _ x =>
      induction c₂ using ConnectedComponent.ind with | _ y =>
      exact ConnectedComponent.sound ((reach_u x).symm.trans (reach_u y))
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
  have hCv_conn' : Nat.card (G'.induce Cv).ConnectedComponent = 1 := by
    have : Nonempty (G'.induce Cv).ConnectedComponent :=
      ⟨(G'.induce Cv).connectedComponentMk ⟨v, hvCv⟩⟩
    have hsub : Subsingleton (G'.induce Cv).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      have reach_v : ∀ x : ↑Cv, (G'.induce Cv).Reachable ⟨v, hvCv⟩ x := by
        intro ⟨x, hxS, ⟨q⟩⟩
        have lift : ∀ {a b : ↑Sᶜ} (r : (G'.induce Sᶜ).Walk a b) (ha : a.1 ∈ Cv),
            (G'.induce Cv).Reachable ⟨a.1, ha⟩ ⟨b.1, walk_stays_in_closed hCv_cl' r ha⟩ := by
          intro a b r ha
          induction r with
          | nil => exact Reachable.refl _
          | @cons p q' s hpq r' ih =>
            have hq : q'.1 ∈ Cv := hCv_cl'.2 p.1 ha q'.1 q'.2 hpq
            exact (Adj.reachable (show (G'.induce Cv).Adj ⟨p.1, ha⟩ ⟨q'.1, hq⟩ from hpq)).trans (ih hq)
        exact lift q hvCv
      induction c₁ using ConnectedComponent.ind with | _ x =>
      induction c₂ using ConnectedComponent.ind with | _ y =>
      exact ConnectedComponent.sound ((reach_v x).symm.trans (reach_v y))
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
  have hD_same : Nat.card (G'.induce D).ConnectedComponent = Nat.card (G.induce D).ConnectedComponent := by
    have e : (G'.induce D) ≃g (G.induce D) :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro ⟨a, ha⟩ ⟨b, hb⟩
          change G.Adj a b ↔ G'.Adj a b
          refine ⟨fun h => hadj_G_of_not_uv a b h ?_, fun h => (deleteEdges_adj.mp h).1⟩
          have hau : a ≠ u := fun he => ha.2 (Or.inl (he ▸ huCu))
          have hav : a ≠ v := fun he => ha.2 (Or.inr (he ▸ hvCv))
          exact ⟨fun h1 => hau h1.1, fun h1 => hav h1.1⟩ }
    exact card_connectedComponent_congr e
  have hun_D : D ∪ (Cu ∪ Cv) = Sᶜ := sdiff_union_of_subset (union_subset hCu_sub hCv_sub)
  have hdisj_D : Disjoint D (Cu ∪ Cv) := disjoint_sdiff_self_left
  have hcG : numComponents G S = Nat.card (G.induce D).ConnectedComponent + 1 := by
    rw [numComponents_eq_add_of_closed_partition hD_cl hCuv_cl hdisj_D hun_D, hCuv_conn]
  have hCuv_cl' : IsClosedIn G' S (Cu ∪ Cv) := by
    refine ⟨union_subset hCu_sub hCv_sub, fun x hx y hy hxy => ?_⟩
    rcases hx with hx | hx
    · exact Or.inl (hCu_cl'.2 x hx y hy hxy)
    · exact Or.inr (hCv_cl'.2 x hx y hy hxy)
  have hcG' : numComponents G' S = numComponents G S + 1 := by
    rw [numComponents_eq_add_of_closed_partition hD_cl' hCuv_cl' hdisj_D hun_D, hD_same]
    have hsplit : Nat.card (G'.induce (Cu ∪ Cv)).ConnectedComponent =
        Nat.card (G'.induce Cu).ConnectedComponent + Nat.card (G'.induce Cv).ConnectedComponent := by
      have h1 : numComponents G' (Cu ∪ Cv)ᶜ = Nat.card (G'.induce (Cu ∪ Cv)).ConnectedComponent := by
        rw [numComponents, compl_compl]
      rw [← h1]
      have hCu_cl2 : IsClosedIn G' (Cu ∪ Cv)ᶜ Cu := by
        refine ⟨by rw [compl_compl]; exact subset_union_left, fun x hx y hy hxy => ?_⟩
        rw [compl_compl] at hy
        exact hCu_cl'.2 x hx y (union_subset hCu_sub hCv_sub hy) hxy
      have hCv_cl2 : IsClosedIn G' (Cu ∪ Cv)ᶜ Cv := by
        refine ⟨by rw [compl_compl]; exact subset_union_right, fun x hx y hy hxy => ?_⟩
        rw [compl_compl] at hy
        exact hCv_cl'.2 x hx y (union_subset hCu_sub hCv_sub hy) hxy
      exact numComponents_eq_add_of_closed_partition hCu_cl2 hCv_cl2 hdisj_uv (by simp)
    rw [hsplit, hCu_conn', hCv_conn', hcG]
  exact ⟨huCu, hvCv, hdisj_uv, hCuv_cl, hD_cl, hCu_cl', hCv_cl', hD_cl', hCuv_conn, hcG, hcG'⟩

/-- **Critical Separator Lemma** (without Menger's theorem):
If `G` is minimally `t`-tough (`t > 0`) and `uv` is an edge with `|N(u) ∩ N(v)| ≥ 2t`,
then there exists a separator `S` of `G` (`c(G - S) ≥ 2`) with `u, v ∉ S`,
`N(u) ∩ N(v) ⊆ S`, `u` and `v` separated in `(G - uv) - S`, and `|S| < t * (c(G - S) + 1)`. -/
lemma exists_critical_separator_of_common_nbrs {G : SimpleGraph V} {t : ℝ}
    (ht : 0 < t) (hG : IsMinimallyTough G t) {u v : V} (huv : G.Adj u v)
    (hcn : 2 * t ≤ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)) :
    ∃ S : Set V,
      ∃ (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ),
        G.neighborSet u ∩ G.neighborSet v ⊆ S ∧
        ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ∧
        1 < numComponents G S ∧
        (S.ncard : ℝ) < t * ((numComponents G S : ℝ) + 1) := by
  let G' := G.deleteEdges {s(u, v)}
  have hnt : ¬ IsTough G' t := hG.2 s(u, v) (by simpa [mem_edgeSet] using huv)
  unfold IsTough at hnt
  push Not at hnt
  obtain ⟨S, hS_gt1, hS_lt⟩ := hnt
  have hu : u ∈ Sᶜ := by
    intro huS
    have heq : numComponents G' S = numComponents G S := by
      unfold numComponents
      have e : (G'.induce Sᶜ) ≃g (G.induce Sᶜ) :=
        { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_rel_iff' := by
            intro ⟨a, ha⟩ ⟨b, hb⟩
            change G.Adj a b ↔ G'.Adj a b
            rw [deleteEdges_adj]
            refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
            simp only [mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ha huS
            · exact hb huS }
      exact card_connectedComponent_congr e
    rw [heq] at hS_gt1 hS_lt
    linarith [hG.1.1 S hS_gt1]
  have hv : v ∈ Sᶜ := by
    intro hvS
    have heq : numComponents G' S = numComponents G S := by
      unfold numComponents
      have e : (G'.induce Sᶜ) ≃g (G.induce Sᶜ) :=
        { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_rel_iff' := by
            intro ⟨a, ha⟩ ⟨b, hb⟩
            change G.Adj a b ↔ G'.Adj a b
            rw [deleteEdges_adj]
            refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
            simp only [mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hb hvS
            · exact ha hvS }
      exact card_connectedComponent_congr e
    rw [heq] at hS_gt1 hS_lt
    linarith [hG.1.1 S hS_gt1]
  have hsep : ¬ (G'.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro hreach
    have heq : numComponents G' S = numComponents G S := by
      unfold numComponents
      have hiff : ∀ a b : ↑Sᶜ, (G'.induce Sᶜ).Reachable a b ↔ (G.induce Sᶜ).Reachable a b := by
        intro a b
        refine ⟨fun ⟨p⟩ => ⟨p.map ({ toFun := id, map_rel' := fun h => (deleteEdges_adj.mp h).1 } :
            (G'.induce Sᶜ) →g (G.induce Sᶜ))⟩, fun h => ?_⟩
        obtain ⟨p⟩ := h
        induction p with
        | nil => exact Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hxy' : (G'.induce Sᶜ).Reachable x y := by
            by_cases h1 : (x.1 = u ∧ y.1 = v) ∨ (x.1 = v ∧ y.1 = u)
            · rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · have hx' : x = ⟨u, hu⟩ := Subtype.ext hx
                have hy' : y = ⟨v, hv⟩ := Subtype.ext hy
                rw [hx', hy']; exact hreach
              · have hx' : x = ⟨v, hv⟩ := Subtype.ext hx
                have hy' : y = ⟨u, hu⟩ := Subtype.ext hy
                rw [hx', hy']; exact hreach.symm
            · apply Adj.reachable
              change G'.Adj x.1 y.1
              rw [deleteEdges_adj]
              refine ⟨hxy, ?_⟩
              simp only [mem_singleton_iff, Sym2.eq_iff]
              exact h1
          exact hxy'.trans ih
      let f : (G'.induce Sᶜ).ConnectedComponent → (G.induce Sᶜ).ConnectedComponent :=
        ConnectedComponent.lift (fun a => (G.induce Sᶜ).connectedComponentMk a)
          (fun _ _ h _ => ConnectedComponent.sound ((hiff _ _).mp ⟨h⟩))
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · intro c₁ c₂ heq
          induction c₁ using ConnectedComponent.ind with | _ a =>
          induction c₂ using ConnectedComponent.ind with | _ b =>
          exact ConnectedComponent.sound ((hiff a b).mpr (ConnectedComponent.exact heq))
        · intro c
          induction c using ConnectedComponent.ind with | _ a =>
          exact ⟨(G'.induce Sᶜ).connectedComponentMk a, rfl⟩
      exact Nat.card_congr (Equiv.ofBijective f hbij)
    rw [heq] at hS_gt1 hS_lt
    linarith [hG.1.1 S hS_gt1]
  have hcn_sub : G.neighborSet u ∩ G.neighborSet v ⊆ S := by
    intro w ⟨hwu, hwv⟩
    by_contra hwS
    have hw_ne_u : w ≠ u := hwu.ne'
    have hw_ne_v : w ≠ v := hwv.ne'
    have h1 : (G'.induce Sᶜ).Adj ⟨u, hu⟩ ⟨w, hwS⟩ := by
      change G'.Adj u w
      rw [deleteEdges_adj]
      refine ⟨hwu, ?_⟩
      simp only [mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · exact hw_ne_v rfl
      · exact huv.ne h
    have h2 : (G'.induce Sᶜ).Adj ⟨w, hwS⟩ ⟨v, hv⟩ := by
      change G'.Adj w v
      rw [deleteEdges_adj]
      refine ⟨hwv.symm, ?_⟩
      simp only [mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hw_ne_u h
      · exact huv.ne h.symm
    exact hsep ((Adj.reachable h1).trans (Adj.reachable h2))
  have hS_ge : 2 * t ≤ (S.ncard : ℝ) := by
    have hle : (G.neighborSet u ∩ G.neighborSet v).ncard ≤ S.ncard :=
      Set.ncard_le_ncard hcn_sub (Set.toFinite S)
    exact hcn.trans (by exact_mod_cast hle)
  have hsplit := deleteEdge_components_split huv hu hv hsep
  have hcG' : numComponents G' S = numComponents G S + 1 := hsplit.2.2.2.2.2.2.2.2.2.2
  have hcG_gt1 : 1 < numComponents G S := by
    by_contra hle
    have hle' : numComponents G' S ≤ 2 := by omega
    have hle_r : (numComponents G' S : ℝ) ≤ 2 := by exact_mod_cast hle'
    have : t * (numComponents G' S : ℝ) ≤ 2 * t := by nlinarith
    linarith
  refine ⟨S, hu, hv, hcn_sub, hsep, hcG_gt1, ?_⟩
  rw [hcG'] at hS_lt
  push_cast at hS_lt
  exact hS_lt

end EdgeDeletion

section SimplicialObstructions

/-- **Isolated-$K_2$ Lemma**:
Let `G` be `t`-tough with `t > 1`, `s` a simplicial vertex of `G`, `u, v ∈ N(s)` distinct,
and `S` a critical separator for `uv` (`c(G - S) ≥ 2`, `u, v ∉ S`, `N(u) ∩ N(v) ⊆ S`,
`u, v` separated in `(G - uv) - S`, `|S| < t * (c(G - S) + 1)`).
Then the component of `u, v` in `G - S` is precisely `{u, v}`, i.e., `Cu = {u}` and `Cv = {v}`,
and consequently `N(u) ∪ N(v) ⊆ S ∪ {u, v}`. -/
lemma isolated_K2_lemma {G : SimpleGraph V} {t : ℝ} (ht : 1 < t) (hG : IsTough G t)
    {s u v : V} (hs : IsSimplicial G s) (hsu : G.Adj s u) (hsv : G.Adj s v) (huv_ne : u ≠ v)
    {S : Set V} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ)
    (hcn_sub : G.neighborSet u ∩ G.neighborSet v ⊆ S)
    (hsep : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hc_gt1 : 1 < numComponents G S)
    (hS_lt : (S.ncard : ℝ) < t * ((numComponents G S : ℝ) + 1)) :
    let G' := G.deleteEdges {s(u, v)}
    let Cu : Set V := {x | ∃ hx : x ∈ Sᶜ, (G'.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
    let Cv : Set V := {x | ∃ hx : x ∈ Sᶜ, (G'.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩}
    Cu = {u} ∧ Cv = {v} ∧
    (∀ w, G.Adj u w → w ∈ S ∨ w = v) ∧
    (∀ w, G.Adj v w → w ∈ S ∨ w = u) := by
  intro G' Cu Cv
  have huv : G.Adj u v := hs hsu hsv huv_ne
  have hsplit := deleteEdge_components_split huv hu hv hsep
  set D : Set V := Sᶜ \ (Cu ∪ Cv)
  have huCu : u ∈ Cu := hsplit.1
  have hvCv : v ∈ Cv := hsplit.2.1
  have hdisj_uv : Disjoint Cu Cv := hsplit.2.2.1
  have hD_cl : IsClosedIn G S D := hsplit.2.2.2.2.1
  have hCu_cl' : IsClosedIn G' S Cu := hsplit.2.2.2.2.2.1
  have hCv_cl' : IsClosedIn G' S Cv := hsplit.2.2.2.2.2.2.1
  have hcG : numComponents G S = Nat.card (G.induce D).ConnectedComponent + 1 :=
    hsplit.2.2.2.2.2.2.2.2.2.1
  -- s ∈ S, and every neighbor of s lies in S ∪ {u, v}
  have hsS : s ∈ S := hcn_sub ⟨hsu.symm, hsv.symm⟩
  have hs_ne_u : s ≠ u := hsu.ne
  have hs_ne_v : s ≠ v := hsv.ne
  have hs_nbr : ∀ w, G.Adj s w → w ∈ S ∨ w = u ∨ w = v := by
    intro w hsw
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    · by_cases hwv : w = v
      · exact Or.inr (Or.inr hwv)
      · exact Or.inl (hcn_sub ⟨(hs hsu hsw (Ne.symm hwu)), (hs hsv hsw (Ne.symm hwv))⟩)
  have hCu_edge : ∀ x ∈ Cu \ {u}, ∀ y ∈ Sᶜ, G.Adj x y → y ∈ Cu := by
    intro x ⟨hxCu, hxu⟩ y hy hxy
    have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdisj_uv hxCu (h ▸ hvCv)
    have hxy' : G'.Adj x y := by
      rw [deleteEdges_adj]
      refine ⟨hxy, ?_⟩
      simp only [mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hxu h
      · exact hxv h
    exact hCu_cl'.2 x hxCu y hy hxy'
  have hCv_edge : ∀ x ∈ Cv \ {v}, ∀ y ∈ Sᶜ, G.Adj x y → y ∈ Cv := by
    intro x ⟨hxCv, hxv⟩ y hy hxy
    have hxu : x ≠ u := fun h => Set.disjoint_left.mp hdisj_uv (h ▸ huCu) hxCv
    have hxy' : G'.Adj x y := by
      rw [deleteEdges_adj]
      refine ⟨hxy, ?_⟩
      simp only [mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hxu h
      · exact hxv h
    exact hCv_cl'.2 x hxCv y hy hxy'
  -- Step 1: Not both (Cu \ {u}) and (Cv \ {v}) can be nonempty!
  have hnot_both : ¬ ((Cu \ {u}).Nonempty ∧ (Cv \ {v}).Nonempty) := by
    rintro ⟨hCu_ne, hCv_ne⟩
    let S' : Set V := (S \ {s}) ∪ {u, v}
    have hS'_card : S'.ncard = S.ncard + 1 := by
      have h1 : (S \ {s}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hsS
      have hpos : 1 ≤ S.ncard := Set.ncard_pos (Set.toFinite S) |>.mpr ⟨s, hsS⟩
      have hu_not : u ∉ S \ {s} := fun h => hu h.1
      have hv_not : v ∉ S \ {s} := fun h => hv h.1
      have h2 : S' = insert u (insert v (S \ {s})) := by ext x; simp [S']
      rw [h2, Set.ncard_insert_of_notMem (by simp [huv_ne, hu_not]) (Set.toFinite _),
        Set.ncard_insert_of_notMem hv_not (Set.toFinite _), h1]
      omega
    have hS'_sub : ∀ x, x ∈ S'ᶜ ↔ (x ∈ Sᶜ ∧ x ≠ u ∧ x ≠ v) ∨ x = s := by
      intro x
      simp only [S', mem_compl_iff, mem_union, mem_sdiff, mem_singleton_iff, mem_insert_iff]
      by_cases hxS : x ∈ S
      · have hxu : x ≠ u := fun h => hu (h ▸ hxS)
        have hxv : x ≠ v := fun h => hv (h ▸ hxS)
        simp [hxS, hxu, hxv]
      · have hxs : x ≠ s := fun h => hxS (h ▸ hsS)
        simp [hxS, hxs]
    have hD_cl2 : IsClosedIn G S' D := by
      refine ⟨fun x hx => (hS'_sub x).mpr (Or.inl ⟨hx.1, fun h => hx.2 (Or.inl (h ▸ huCu)),
        fun h => hx.2 (Or.inr (h ▸ hvCv))⟩), fun x hx y hy hxy => ?_⟩
      rcases (hS'_sub y).mp hy with ⟨hyS, _, _⟩ | rfl
      · exact hD_cl.2 x hx y hyS hxy
      · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
        · exact absurd hxS hx.1
        · exact absurd (Or.inl huCu) hx.2
        · exact absurd (Or.inr hvCv) hx.2
    have hs_cl2 : IsClosedIn G S' {s} := by
      refine ⟨fun x hx => by rw [mem_singleton_iff.mp hx]; exact (hS'_sub s).mpr (Or.inr rfl), by
        rintro x rfl y hy hxy
        rcases (hS'_sub y).mp hy with ⟨hyS, hyu, hyv⟩ | rfl
        · rcases hs_nbr y hxy with hyS' | rfl | rfl
          · exact absurd hyS' hyS
          · exact absurd rfl hyu
          · exact absurd rfl hyv
        · rfl⟩
    have hCu_cl2 : IsClosedIn G S' (Cu \ {u}) := by
      refine ⟨fun x ⟨hxCu, hxu⟩ => (hS'_sub x).mpr (Or.inl ⟨hCu_cl'.1 hxCu, hxu,
        fun h => Set.disjoint_left.mp hdisj_uv hxCu (h ▸ hvCv)⟩), fun x hx y hy hxy => ?_⟩
      rcases (hS'_sub y).mp hy with ⟨hyS, hyu, _⟩ | rfl
      · exact ⟨hCu_edge x hx y hyS hxy, hyu⟩
      · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
        · exact absurd hxS (hCu_cl'.1 hx.1)
        · exact absurd rfl hx.2
        · exact absurd hvCv (Set.disjoint_left.mp hdisj_uv hx.1)
    have hCv_cl2 : IsClosedIn G S' (Cv \ {v}) := by
      refine ⟨fun x ⟨hxCv, hxv⟩ => (hS'_sub x).mpr (Or.inl ⟨hCv_cl'.1 hxCv,
        fun h => Set.disjoint_left.mp hdisj_uv (h ▸ huCu) hxCv, hxv⟩), fun x hx y hy hxy => ?_⟩
      rcases (hS'_sub y).mp hy with ⟨hyS, _, hyv⟩ | rfl
      · exact ⟨hCv_edge x hx y hyS hxy, hyv⟩
      · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
        · exact absurd hxS (hCv_cl'.1 hx.1)
        · exact absurd hx.1 (Set.disjoint_left.mp hdisj_uv huCu)
        · exact absurd rfl hx.2
    let P : Fin 4 → Set V
      | 0 => D
      | 1 => {s}
      | 2 => Cu \ {u}
      | 3 => Cv \ {v}
    have hP_cl : ∀ i, IsClosedIn G S' (P i) := fun i => by fin_cases i <;> assumption
    have hP_disj : Pairwise fun i j => Disjoint (P i) (P j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
        (dsimp only [P]; rw [Set.disjoint_left]; intro x hx1 hx2)
      · exact hx1.1 (hx2 ▸ hsS)
      · exact hx1.2 (Or.inl hx2.1)
      · exact hx1.2 (Or.inr hx2.1)
      · exact hx2.1 (hx1 ▸ hsS)
      · exact hCu_cl'.1 hx2.1 (hx1 ▸ hsS)
      · exact hCv_cl'.1 hx2.1 (hx1 ▸ hsS)
      · exact hx2.2 (Or.inl hx1.1)
      · exact hCu_cl'.1 hx1.1 (hx2 ▸ hsS)
      · exact Set.disjoint_left.mp hdisj_uv hx1.1 hx2.1
      · exact hx2.2 (Or.inr hx1.1)
      · exact hCv_cl'.1 hx1.1 (hx2 ▸ hsS)
      · exact Set.disjoint_left.mp hdisj_uv hx2.1 hx1.1
    have hsum := numComponents_ge_sum_of_closed hP_cl hP_disj
    rw [Fin.sum_univ_four] at hsum
    have h1 : 1 ≤ Nat.card (G.induce {s}).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty ⟨s, rfl⟩
    have h2 : 1 ≤ Nat.card (G.induce (Cu \ {u})).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty hCu_ne
    have h3 : 1 ≤ Nat.card (G.induce (Cv \ {v})).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty hCv_ne
    have hc_ge : numComponents G S + 2 ≤ numComponents G S' := by
      dsimp [P] at hsum; omega
    have hS'_gt1 : 1 < numComponents G S' := by omega
    have htough := hG S' hS'_gt1
    rw [hS'_card] at htough
    have hc_ge_r : (numComponents G S : ℝ) + 2 ≤ (numComponents G S' : ℝ) := by exact_mod_cast hc_ge
    push_cast at htough
    nlinarith
  -- Step 2: If Cu = {u}, then Cv = {v} (cannot have Cv \ {v} nonempty!)
  have hnot_Cv_only : (Cu \ {u}) = ∅ → ¬ (Cv \ {v}).Nonempty := by
    intro hCu_empty hCv_ne
    let S' : Set V := (S \ {s}) ∪ {v}
    have hS'_card : S'.ncard = S.ncard := by
      have h1 : (S \ {s}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hsS
      have hpos : 1 ≤ S.ncard := Set.ncard_pos (Set.toFinite S) |>.mpr ⟨s, hsS⟩
      have hv_not : v ∉ S \ {s} := fun h => hv h.1
      have h2 : S' = insert v (S \ {s}) := by ext x; simp [S']
      rw [h2, Set.ncard_insert_of_notMem hv_not (Set.toFinite _), h1]; omega
    have hS'_sub : ∀ x, x ∈ S'ᶜ ↔ (x ∈ Sᶜ ∧ x ≠ v) ∨ x = s := by
      intro x
      simp only [S', mem_compl_iff, mem_union, mem_sdiff, mem_singleton_iff]
      by_cases hxS : x ∈ S
      · have hxv : x ≠ v := fun h => hv (h ▸ hxS)
        simp [hxS, hxv]
      · have hxs : x ≠ s := fun h => hxS (h ▸ hsS)
        simp [hxS, hxs]
    have hu_edge : ∀ y ∈ Sᶜ, G.Adj u y → y = v := by
      intro y hy huy
      by_cases hyv : y = v
      · exact hyv
      · have huy' : G'.Adj u y := by
          rw [deleteEdges_adj]
          refine ⟨huy, ?_⟩
          simp only [mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hyv h
          · exact huv.ne h
        have hyCu : y ∈ Cu := ⟨hy, Adj.reachable huy'⟩
        have hyu : y ≠ u := huy.ne'
        have : y ∈ Cu \ {u} := ⟨hyCu, hyu⟩
        rw [hCu_empty] at this
        exact False.elim this
    have hD_cl2 : IsClosedIn G S' D := by
      refine ⟨fun x hx => (hS'_sub x).mpr (Or.inl ⟨hx.1, fun h => hx.2 (Or.inr (h ▸ hvCv))⟩),
        fun x hx y hy hxy => ?_⟩
      rcases (hS'_sub y).mp hy with ⟨hyS, _⟩ | rfl
      · exact hD_cl.2 x hx y hyS hxy
      · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
        · exact absurd hxS hx.1
        · exact absurd (Or.inl huCu) hx.2
        · exact absurd (Or.inr hvCv) hx.2
    have hsu_cl2 : IsClosedIn G S' {s, u} := by
      refine ⟨fun x hx => by
        rcases hx with hx | hx
        · rw [hx]; exact (hS'_sub s).mpr (Or.inr rfl)
        · rw [mem_singleton_iff.mp hx]; exact (hS'_sub u).mpr (Or.inl ⟨hu, huv_ne⟩), by
        rintro x (rfl | rfl) y hy hxy
        · rcases (hS'_sub y).mp hy with ⟨hyS, hyv⟩ | rfl
          · rcases hs_nbr y hxy with hyS' | rfl | rfl
            · exact absurd hyS' hyS
            · exact Or.inr rfl
            · exact absurd rfl hyv
          · exact Or.inl rfl
        · rcases (hS'_sub y).mp hy with ⟨hyS, hyv⟩ | rfl
          · exact absurd (hu_edge y hyS hxy) hyv
          · exact Or.inl rfl⟩
    have hCv_cl2 : IsClosedIn G S' (Cv \ {v}) := by
      refine ⟨fun x ⟨hxCv, hxv⟩ => (hS'_sub x).mpr (Or.inl ⟨hCv_cl'.1 hxCv, hxv⟩),
        fun x hx y hy hxy => ?_⟩
      rcases (hS'_sub y).mp hy with ⟨hyS, hyv⟩ | rfl
      · exact ⟨hCv_edge x hx y hyS hxy, hyv⟩
      · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
        · exact absurd hxS (hCv_cl'.1 hx.1)
        · exact absurd hx.1 (Set.disjoint_left.mp hdisj_uv huCu)
        · exact absurd rfl hx.2
    let P : Fin 3 → Set V
      | 0 => D
      | 1 => {s, u}
      | 2 => Cv \ {v}
    have hP_cl : ∀ i, IsClosedIn G S' (P i) := fun i => by fin_cases i <;> assumption
    have hP_disj : Pairwise fun i j => Disjoint (P i) (P j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
        (dsimp only [P]; rw [Set.disjoint_left]; intro x hx1 hx2)
      · rcases hx2 with rfl | rfl
        · exact hx1.1 hsS
        · exact hx1.2 (Or.inl huCu)
      · exact hx1.2 (Or.inr hx2.1)
      · rcases hx1 with rfl | rfl
        · exact hx2.1 hsS
        · exact hx2.2 (Or.inl huCu)
      · rcases hx1 with rfl | rfl
        · exact hCv_cl'.1 hx2.1 hsS
        · exact Set.disjoint_left.mp hdisj_uv huCu hx2.1
      · exact hx2.2 (Or.inr hx1.1)
      · rcases hx2 with rfl | rfl
        · exact hCv_cl'.1 hx1.1 hsS
        · exact Set.disjoint_left.mp hdisj_uv huCu hx1.1
    have hsum := numComponents_ge_sum_of_closed hP_cl hP_disj
    rw [Fin.sum_univ_three] at hsum
    have h1 : 1 ≤ Nat.card (G.induce {s, u}).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty ⟨s, Or.inl rfl⟩
    have h2 : 1 ≤ Nat.card (G.induce (Cv \ {v})).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty hCv_ne
    have hc_ge : numComponents G S + 1 ≤ numComponents G S' := by
      dsimp [P] at hsum; omega
    have hS'_gt1 : 1 < numComponents G S' := by omega
    have htough := hG S' hS'_gt1
    rw [hS'_card] at htough
    have hc_ge_r : (numComponents G S : ℝ) + 1 ≤ (numComponents G S' : ℝ) := by exact_mod_cast hc_ge
    nlinarith
  -- Step 3: Symmetrically, if Cv = {v}, then Cu = {u}
  have hnot_Cu_only : (Cv \ {v}) = ∅ → ¬ (Cu \ {u}).Nonempty := by
    intro hCv_empty hCu_ne
    let S' : Set V := (S \ {s}) ∪ {u}
    have hS'_card : S'.ncard = S.ncard := by
      have h1 : (S \ {s}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hsS
      have hpos : 1 ≤ S.ncard := Set.ncard_pos (Set.toFinite S) |>.mpr ⟨s, hsS⟩
      have hu_not : u ∉ S \ {s} := fun h => hu h.1
      have h2 : S' = insert u (S \ {s}) := by ext x; simp [S']
      rw [h2, Set.ncard_insert_of_notMem hu_not (Set.toFinite _), h1]; omega
    have hS'_sub : ∀ x, x ∈ S'ᶜ ↔ (x ∈ Sᶜ ∧ x ≠ u) ∨ x = s := by
      intro x
      simp only [S', mem_compl_iff, mem_union, mem_sdiff, mem_singleton_iff]
      by_cases hxS : x ∈ S
      · have hxu : x ≠ u := fun h => hu (h ▸ hxS)
        simp [hxS, hxu]
      · have hxs : x ≠ s := fun h => hxS (h ▸ hsS)
        simp [hxS, hxs]
    have hv_edge : ∀ y ∈ Sᶜ, G.Adj v y → y = u := by
      intro y hy hvy
      by_cases hyu : y = u
      · exact hyu
      · have hvy' : G'.Adj v y := by
          rw [deleteEdges_adj]
          refine ⟨hvy, ?_⟩
          simp only [mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact huv.ne h.symm
          · exact hyu h
        have hyCv : y ∈ Cv := ⟨hy, Adj.reachable hvy'⟩
        have hyv : y ≠ v := hvy.ne'
        have : y ∈ Cv \ {v} := ⟨hyCv, hyv⟩
        rw [hCv_empty] at this
        exact False.elim this
    have hD_cl2 : IsClosedIn G S' D := by
      refine ⟨fun x hx => (hS'_sub x).mpr (Or.inl ⟨hx.1, fun h => hx.2 (Or.inl (h ▸ huCu))⟩),
        fun x hx y hy hxy => ?_⟩
      rcases (hS'_sub y).mp hy with ⟨hyS, _⟩ | rfl
      · exact hD_cl.2 x hx y hyS hxy
      · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
        · exact absurd hxS hx.1
        · exact absurd (Or.inl huCu) hx.2
        · exact absurd (Or.inr hvCv) hx.2
    have hsv_cl2 : IsClosedIn G S' {s, v} := by
      refine ⟨fun x hx => by
        rcases hx with hx | hx
        · rw [hx]; exact (hS'_sub s).mpr (Or.inr rfl)
        · rw [mem_singleton_iff.mp hx]; exact (hS'_sub v).mpr (Or.inl ⟨hv, huv_ne.symm⟩), by
        rintro x (rfl | rfl) y hy hxy
        · rcases (hS'_sub y).mp hy with ⟨hyS, hyu⟩ | rfl
          · rcases hs_nbr y hxy with hyS' | rfl | rfl
            · exact absurd hyS' hyS
            · exact absurd rfl hyu
            · exact Or.inr rfl
          · exact Or.inl rfl
        · rcases (hS'_sub y).mp hy with ⟨hyS, hyu⟩ | rfl
          · exact absurd (hv_edge y hyS hxy) hyu
          · exact Or.inl rfl⟩
    have hCu_cl2 : IsClosedIn G S' (Cu \ {u}) := by
      refine ⟨fun x ⟨hxCu, hxu⟩ => (hS'_sub x).mpr (Or.inl ⟨hCu_cl'.1 hxCu, hxu⟩),
        fun x hx y hy hxy => ?_⟩
      rcases (hS'_sub y).mp hy with ⟨hyS, hyu⟩ | rfl
      · exact ⟨hCu_edge x hx y hyS hxy, hyu⟩
      · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
        · exact absurd hxS (hCu_cl'.1 hx.1)
        · exact absurd rfl hx.2
        · exact absurd hvCv (Set.disjoint_left.mp hdisj_uv hx.1)
    let P : Fin 3 → Set V
      | 0 => D
      | 1 => {s, v}
      | 2 => Cu \ {u}
    have hP_cl : ∀ i, IsClosedIn G S' (P i) := fun i => by fin_cases i <;> assumption
    have hP_disj : Pairwise fun i j => Disjoint (P i) (P j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
        (dsimp only [P]; rw [Set.disjoint_left]; intro x hx1 hx2)
      · rcases hx2 with rfl | rfl
        · exact hx1.1 hsS
        · exact hx1.2 (Or.inr hvCv)
      · exact hx1.2 (Or.inl hx2.1)
      · rcases hx1 with rfl | rfl
        · exact hx2.1 hsS
        · exact hx2.2 (Or.inr hvCv)
      · rcases hx1 with rfl | rfl
        · exact hCu_cl'.1 hx2.1 hsS
        · exact Set.disjoint_left.mp hdisj_uv hx2.1 hvCv
      · exact hx2.2 (Or.inl hx1.1)
      · rcases hx2 with rfl | rfl
        · exact hCu_cl'.1 hx1.1 hsS
        · exact Set.disjoint_left.mp hdisj_uv hx1.1 hvCv
    have hsum := numComponents_ge_sum_of_closed hP_cl hP_disj
    rw [Fin.sum_univ_three] at hsum
    have h1 : 1 ≤ Nat.card (G.induce {s, v}).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty ⟨s, Or.inl rfl⟩
    have h2 : 1 ≤ Nat.card (G.induce (Cu \ {u})).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty hCu_ne
    have hc_ge : numComponents G S + 1 ≤ numComponents G S' := by
      dsimp [P] at hsum; omega
    have hS'_gt1 : 1 < numComponents G S' := by omega
    have htough := hG S' hS'_gt1
    rw [hS'_card] at htough
    have hc_ge_r : (numComponents G S : ℝ) + 1 ≤ (numComponents G S' : ℝ) := by exact_mod_cast hc_ge
    nlinarith
  -- Combine Steps 1, 2, 3!
  have hCu_eq : Cu = {u} := by
    by_contra hne
    have hCu_ne : (Cu \ {u}).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro hempty
      apply hne
      ext x; refine ⟨fun hx => ?_, fun hx => hx ▸ huCu⟩
      by_contra hxu
      have : x ∈ Cu \ {u} := ⟨hx, hxu⟩
      rw [hempty] at this; exact this
    have hCv_empty : Cv \ {v} = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      exact fun hCv_ne => hnot_both ⟨hCu_ne, hCv_ne⟩
    exact hnot_Cu_only hCv_empty hCu_ne
  have hCv_eq : Cv = {v} := by
    have hCu_empty : Cu \ {u} = ∅ := by rw [hCu_eq]; simp
    have hCv_empty : Cv \ {v} = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      exact hnot_Cv_only hCu_empty
    ext x; refine ⟨fun hx => ?_, fun hx => hx ▸ hvCv⟩
    by_contra hxv
    have : x ∈ Cv \ {v} := ⟨hx, hxv⟩
    rw [hCv_empty] at this; exact this
  have hu_nbr : ∀ w, G.Adj u w → w ∈ S ∨ w = v := by
    intro w huw
    by_cases hwS : w ∈ S
    · exact Or.inl hwS
    · right
      have hw : w ∈ Cu ∪ Cv := hsplit.2.2.2.1.2 u (Or.inl huCu) w hwS huw
      rw [hCu_eq, hCv_eq] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl huw.ne
      · rfl
  have hv_nbr : ∀ w, G.Adj v w → w ∈ S ∨ w = u := by
    intro w hvw
    by_cases hwS : w ∈ S
    · exact Or.inl hwS
    · right
      have hw : w ∈ Cu ∪ Cv := hsplit.2.2.2.1.2 v (Or.inr hvCv) w hwS hvw
      rw [hCu_eq, hCv_eq] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact absurd rfl hvw.ne
  exact ⟨hCu_eq, hCv_eq, hu_nbr, hv_nbr⟩

/-- **$W(S)$ Cardinality Bound**:
Under the hypotheses of the Isolated-$K_2$ Lemma, let `D = Sᶜ \ {u, v}` and
`W = {w ∈ S | ∀ d ∈ D, ¬ G.Adj w d}`. Then `|W| < t`. -/
lemma card_W_lt_t {G : SimpleGraph V} {t : ℝ} (ht : 1 < t) (hG : IsTough G t)
    {s u v : V} (hs : IsSimplicial G s) (hsu : G.Adj s u) (hsv : G.Adj s v) (huv_ne : u ≠ v)
    {S : Set V} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ)
    (hcn_sub : G.neighborSet u ∩ G.neighborSet v ⊆ S)
    (hsep : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hc_gt1 : 1 < numComponents G S)
    (hS_lt : (S.ncard : ℝ) < t * ((numComponents G S : ℝ) + 1)) :
    let D : Set V := Sᶜ \ {u, v}
    let W : Set V := {w ∈ S | ∀ d ∈ D, ¬ G.Adj w d}
    (W.ncard : ℝ) < t := by
  intro D W
  have huv : G.Adj u v := hs hsu hsv huv_ne
  have hiso := isolated_K2_lemma ht hG hs hsu hsv huv_ne hu hv hcn_sub hsep hc_gt1 hS_lt
  have hsplit := deleteEdge_components_split huv hu hv hsep
  have hD_eq : Sᶜ \ ({x | ∃ hx : x ∈ Sᶜ, ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩} ∪
      {x | ∃ hx : x ∈ Sᶜ, ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩}) = D := by
    rw [hiso.1, hiso.2.1]
    ext x
    simp only [D, mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
  have hD_cl : IsClosedIn G S D := by rw [← hD_eq]; exact hsplit.2.2.2.2.1
  have hcG : numComponents G S = Nat.card (G.induce D).ConnectedComponent + 1 := by
    rw [← hD_eq]; exact hsplit.2.2.2.2.2.2.2.2.2.1
  let S' : Set V := S \ W
  have hW_sub : W ⊆ S := fun _ hw => hw.1
  have hS'_card : S'.ncard + W.ncard = S.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hW_sub (Set.toFinite S)
  have hS'_compl : S'ᶜ = D ∪ (W ∪ {u, v}) := by
    ext x
    simp only [S', D, mem_compl_iff, mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    by_cases hxS : x ∈ S
    · have hxu : x ≠ u := fun h => hu (h ▸ hxS)
      have hxv : x ≠ v := fun h => hv (h ▸ hxS)
      simp [hxS, hxu, hxv]
    · simp only [hxS, false_and, not_false_eq_true, true_and, true_iff]
      tauto
  have hD_cl2 : IsClosedIn G S' D := by
    refine ⟨fun x hx => by rw [hS'_compl]; exact Or.inl hx, fun x hx y hy hxy => ?_⟩
    rw [hS'_compl] at hy
    rcases hy with hyD | (hyW | (rfl | rfl))
    · exact hyD
    · exact absurd hxy.symm (hyW.2 x hx)
    · rcases hiso.2.2.1 x hxy.symm with hxS | rfl
      · exact absurd hxS hx.1
      · exact absurd (Or.inr rfl) hx.2
    · rcases hiso.2.2.2 x hxy.symm with hxS | rfl
      · exact absurd hxS hx.1
      · exact absurd (Or.inl rfl) hx.2
  have hWuv_cl2 : IsClosedIn G S' (W ∪ {u, v}) := by
    refine ⟨fun x hx => by rw [hS'_compl]; exact Or.inr hx, fun x hx y hy hxy => ?_⟩
    rw [hS'_compl] at hy
    rcases hy with hyD | hyW
    · exfalso
      rcases hx with hxW | (rfl | rfl)
      · exact hxW.2 y hyD hxy
      · rcases hiso.2.2.1 y hxy with hyS | rfl
        · exact hyD.1 hyS
        · exact hyD.2 (Or.inr rfl)
      · rcases hiso.2.2.2 y hxy with hyS | rfl
        · exact hyD.1 hyS
        · exact hyD.2 (Or.inl rfl)
    · exact hyW
  have hdisj : Disjoint D (W ∪ {u, v}) := by
    rw [Set.disjoint_left]
    intro x hxD hxW
    rcases hxW with hxW | (rfl | rfl)
    · exact hxD.1 hxW.1
    · exact hxD.2 (Or.inl rfl)
    · exact hxD.2 (Or.inr rfl)
  have hc_ge : numComponents G S ≤ numComponents G S' := by
    rw [numComponents_eq_add_of_closed_partition hD_cl2 hWuv_cl2 hdisj hS'_compl.symm, hcG]
    have hpos : 1 ≤ Nat.card (G.induce (W ∪ {u, v})).ConnectedComponent :=
      card_connectedComponent_pos_of_nonempty ⟨u, Or.inr (Or.inl rfl)⟩
    omega
  have hS'_gt1 : 1 < numComponents G S' := by omega
  have htough := hG S' hS'_gt1
  have hcard_r : (S'.ncard : ℝ) + (W.ncard : ℝ) = (S.ncard : ℝ) := by exact_mod_cast hS'_card
  have hc_ge_r : (numComponents G S : ℝ) ≤ (numComponents G S' : ℝ) := by exact_mod_cast hc_ge
  nlinarith

/-- **Outside-Neighborhood Escape Lemma**:
Under the hypotheses of the Isolated-$K_2$ Lemma, every vertex `w ∈ S` with `w ≠ s` and
`¬ G.Adj s w` MUST have a neighbor in `D = Sᶜ \ {u, v}`. -/
lemma outside_closed_nbr_escape {G : SimpleGraph V} {t : ℝ} (ht : 1 < t) (hG : IsTough G t)
    {s u v : V} (hs : IsSimplicial G s) (hsu : G.Adj s u) (hsv : G.Adj s v) (huv_ne : u ≠ v)
    {S : Set V} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ)
    (hcn_sub : G.neighborSet u ∩ G.neighborSet v ⊆ S)
    (hsep : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hc_gt1 : 1 < numComponents G S)
    (hS_lt : (S.ncard : ℝ) < t * ((numComponents G S : ℝ) + 1))
    {w : V} (hwS : w ∈ S) (hws : w ≠ s) (hnsw : ¬ G.Adj s w) :
    ∃ d ∈ Sᶜ \ {u, v}, G.Adj w d := by
  by_contra hno
  push Not at hno
  have huv : G.Adj u v := hs hsu hsv huv_ne
  have hiso := isolated_K2_lemma ht hG hs hsu hsv huv_ne hu hv hcn_sub hsep hc_gt1 hS_lt
  have hsplit := deleteEdge_components_split huv hu hv hsep
  set D : Set V := Sᶜ \ {u, v}
  have hD_eq : Sᶜ \ ({x | ∃ hx : x ∈ Sᶜ, ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩} ∪
      {x | ∃ hx : x ∈ Sᶜ, ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩}) = D := by
    rw [hiso.1, hiso.2.1]
    ext x
    simp only [D, mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
  have hD_cl : IsClosedIn G S D := by rw [← hD_eq]; exact hsplit.2.2.2.2.1
  have hcG : numComponents G S = Nat.card (G.induce D).ConnectedComponent + 1 := by
    rw [← hD_eq]; exact hsplit.2.2.2.2.2.2.2.2.2.1
  have hsS : s ∈ S := hcn_sub ⟨hsu.symm, hsv.symm⟩
  have hs_nbr : ∀ x, G.Adj s x → x ∈ S ∨ x = u ∨ x = v := by
    intro x hsx
    by_cases hxu : x = u
    · exact Or.inr (Or.inl hxu)
    · by_cases hxv : x = v
      · exact Or.inr (Or.inr hxv)
      · exact Or.inl (hcn_sub ⟨hs hsu hsx (Ne.symm hxu), hs hsv hsx (Ne.symm hxv)⟩)
  let S' : Set V := (S \ {s, w}) ∪ {u, v}
  have hS'_card : S'.ncard = S.ncard := by
    have hsw_sub : ({s, w} : Set V) ⊆ S := by
      rintro x (rfl | rfl); exacts [hsS, hwS]
    have hsw_card : ({s, w} : Set V).ncard = 2 := Set.ncard_pair hws.symm
    have hdiff : (S \ {s, w}).ncard + 2 = S.ncard := by
      rw [← hsw_card]; exact Set.ncard_sdiff_add_ncard_of_subset hsw_sub (Set.toFinite S)
    have hu_not : u ∉ S \ {s, w} := fun h => hu h.1
    have hv_not : v ∉ S \ {s, w} := fun h => hv h.1
    have h2 : S' = insert u (insert v (S \ {s, w})) := by ext x; simp [S']
    rw [h2, Set.ncard_insert_of_notMem (by simp [huv_ne, hu_not]) (Set.toFinite _),
      Set.ncard_insert_of_notMem hv_not (Set.toFinite _)]
    omega
  have hS'_compl : S'ᶜ = D ∪ {s} ∪ {w} := by
    ext x
    simp only [S', D, mem_compl_iff, mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hxS : x ∈ S
    · have hxu : x ≠ u := fun h => hu (h ▸ hxS)
      have hxv : x ≠ v := fun h => hv (h ▸ hxS)
      simp [hxS, hxu, hxv]
      tauto
    · have hxs : x ≠ s := fun h => hxS (h ▸ hsS)
      have hxw : x ≠ w := fun h => hxS (h ▸ hwS)
      simp [hxS, hxs, hxw]
  have hD_cl2 : IsClosedIn G S' D := by
    refine ⟨fun x hx => by rw [hS'_compl]; exact Or.inl (Or.inl hx), fun x hx y hy hxy => ?_⟩
    rw [hS'_compl] at hy
    rcases hy with (hyD | rfl) | rfl
    · exact hyD
    · rcases hs_nbr x hxy.symm with hxS | rfl | rfl
      · exact absurd hxS hx.1
      · exact absurd (Or.inl rfl) hx.2
      · exact absurd (Or.inr rfl) hx.2
    · exact absurd hxy.symm (hno x hx)
  have hs_cl2 : IsClosedIn G S' {s} := by
    refine ⟨by rintro x rfl; rw [hS'_compl]; exact Or.inl (Or.inr rfl), by
      rintro x rfl y hy hxy
      rw [hS'_compl] at hy
      rcases hy with (hyD | rfl) | rfl
      · rcases hs_nbr y hxy with hyS | rfl | rfl
        · exact absurd hyS hyD.1
        · exact absurd (Or.inl rfl) hyD.2
        · exact absurd (Or.inr rfl) hyD.2
      · rfl
      · exact absurd hxy hnsw⟩
  have hw_cl2 : IsClosedIn G S' {w} := by
    refine ⟨by rintro x rfl; rw [hS'_compl]; exact Or.inr rfl, by
      rintro x rfl y hy hxy
      rw [hS'_compl] at hy
      rcases hy with (hyD | rfl) | rfl
      · exact absurd hxy (hno y hyD)
      · exact absurd hxy.symm hnsw
      · rfl⟩
  let P : Fin 3 → Set V
    | 0 => D
    | 1 => {s}
    | 2 => {w}
  have hP_cl : ∀ i, IsClosedIn G S' (P i) := fun i => by fin_cases i <;> assumption
  have hP_disj : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      (dsimp only [P]; rw [Set.disjoint_left]; intro x hx1 hx2)
    · exact hx1.1 (hx2 ▸ hsS)
    · exact hx1.1 (hx2 ▸ hwS)
    · exact hx2.1 (hx1 ▸ hsS)
    · exact hws.symm (hx1.symm.trans hx2)
    · exact hx2.1 (hx1 ▸ hwS)
    · exact hws (hx1.symm.trans hx2)
  have hsum := numComponents_ge_sum_of_closed hP_cl hP_disj
  rw [Fin.sum_univ_three] at hsum
  have h1 : 1 ≤ Nat.card (G.induce {s}).ConnectedComponent :=
    card_connectedComponent_pos_of_nonempty ⟨s, rfl⟩
  have h2 : 1 ≤ Nat.card (G.induce {w}).ConnectedComponent :=
    card_connectedComponent_pos_of_nonempty ⟨w, rfl⟩
  have hc_ge : numComponents G S + 1 ≤ numComponents G S' := by
    dsimp [P] at hsum; omega
  have hS'_gt1 : 1 < numComponents G S' := by omega
  have htough := hG S' hS'_gt1
  rw [hS'_card] at htough
  have hc_ge_r : (numComponents G S : ℝ) + 1 ≤ (numComponents G S' : ℝ) := by exact_mod_cast hc_ge
  nlinarith

/-- **Simplicial-Neighbor Obstruction Theorem**:
In a minimally `t`-tough graph `G` with `t > 1`, let `s₁` and `s₂` be two non-adjacent
simplicial vertices (`s₁ ≠ s₂`, `¬ G.Adj s₁ s₂`) sharing a common neighbor `u`.
If there exists another neighbor `v ∈ N(s₁) \ {u}` such that `|N(u) ∩ N(v)| ≥ 2t`,
then we obtain a contradiction (`False`). -/
theorem simplicial_neighbor_obstruction {G : SimpleGraph V} {t : ℝ}
    (ht : 1 < t) (hG : IsMinimallyTough G t)
    {s₁ s₂ u v : V}
    (hs₁ : IsSimplicial G s₁) (hs₂ : IsSimplicial G s₂)
    (hne : s₁ ≠ s₂) (hnadj : ¬ G.Adj s₁ s₂)
    (hs₁u : G.Adj s₁ u) (hs₂u : G.Adj s₂ u)
    (hs₁v : G.Adj s₁ v) (huv_ne : u ≠ v)
    (hcn : 2 * t ≤ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)) : False := by
  have huv : G.Adj u v := hs₁ hs₁u hs₁v huv_ne
  obtain ⟨S, hu, hv, hcn_sub, hsep, hc_gt1, hS_lt⟩ :=
    exists_critical_separator_of_common_nbrs (by linarith) hG huv hcn
  have hiso := isolated_K2_lemma ht hG.1.1 hs₁ hs₁u hs₁v huv_ne hu hv hcn_sub hsep hc_gt1 hS_lt
  -- s₂ is adjacent to u, and s₂ ≠ v (since s₁ ~ v while ¬ s₁ ~ s₂), so s₂ ∈ S!
  have hs₂_ne_v : s₂ ≠ v := fun h => hnadj (h ▸ hs₁v)
  have hs₂S : s₂ ∈ S := (hiso.2.2.1 s₂ hs₂u.symm).resolve_right hs₂_ne_v
  -- By Outside-Neighborhood Escape, s₂ has a neighbor d ∈ D = Sᶜ \ {u, v}
  obtain ⟨d, hdD, hs₂d⟩ :=
    outside_closed_nbr_escape ht hG.1.1 hs₁ hs₁u hs₁v huv_ne hu hv hcn_sub hsep hc_gt1 hS_lt
      hs₂S hne.symm hnadj
  -- Since s₂ is simplicial and u, d ∈ N(s₂), we have u ~ d!
  have hdu : u ≠ d := fun h => hdD.2 (Or.inl h.symm)
  have hud : G.Adj u d := hs₂ hs₂u hs₂d hdu
  -- Contradicts u having all neighbors in S ∪ {v}!
  rcases hiso.2.2.1 d hud with hdS | rfl
  · exact hdD.1 hdS
  · exact hdD.2 (Or.inr rfl)

end SimplicialObstructions

end ChordalToughness
