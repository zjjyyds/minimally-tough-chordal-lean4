import ChordalToughness.ToughnessLemmas

/-!
# Chordal Graph Structure: Dirac's Theorem and Gavril's Clique Tree Theorem

This file proves the classical structural characterizations of finite chordal graphs directly
from the forbidden-induced-cycle definition `IsChordal G`:
1. `IsChordal.induce`: chordality is hereditary under induced subgraphs.
2. `isClique_of_isMinimalSeparator`: every inclusion-minimal `a`-`b` separator in a chordal
   graph is a clique (Dirac 1961).
3. `exists_two_nonadj_simplicial`: every finite non-complete chordal graph has two non-adjacent
   simplicial vertices (Dirac 1961).
4. `exists_cliqueTree`: every finite nonempty connected chordal graph admits a clique tree
   bijecting onto its maximal cliques and satisfying the running intersection property
   (Gavril 1974).
-/

namespace ChordalToughness

open SimpleGraph Set

variable {V : Type*}

/-- Chordality is preserved by induced subgraphs. -/
lemma IsChordal.induce {G : SimpleGraph V} (hG : IsChordal G) (U : Set V) :
    IsChordal (G.induce U) := by
  intro k hk ⟨f⟩
  exact hG k hk ⟨(Embedding.induce U).comp f⟩

/-- Helper: building a `cycleGraph k ↪g G` from a nodup list `L` of length `k ≥ 4` whose
consecutive (cyclic) pairs are adjacent and no non-consecutive pairs are adjacent. -/
lemma isIndContained_cycleGraph_of_list {G : SimpleGraph V} (L : List V)
    (hlen : 4 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ i : Fin L.length,
      G.Adj (L.get i) (L.get ⟨(i.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩))
    (hchord : ∀ i j : Fin L.length, G.Adj (L.get i) (L.get j) →
      (i.1 + 1) % L.length = j.1 ∨ (j.1 + 1) % L.length = i.1) :
    (cycleGraph L.length).IsIndContained G := by
  have hpos : 0 < L.length := by omega
  haveI : NeZero L.length := ⟨by omega⟩
  have hfin_adj : ∀ a b : Fin L.length,
      (cycleGraph L.length).Adj a b ↔
        (a.1 + 1) % L.length = b.1 ∨ (b.1 + 1) % L.length = a.1 := by
    intro a b
    rw [cycleGraph_adj']
    have hstep : ∀ x y : Fin L.length,
        (y - x).val = 1 ↔ (x.1 + 1) % L.length = y.1 := by
      intro x y
      have h1val : (1 : Fin L.length).val = 1 := by
        simp [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L.length)]
      constructor
      · intro h
        have hsub : y - x = 1 := Fin.ext (by rw [h, h1val])
        have h1 : y = x + 1 := eq_add_of_sub_eq' hsub
        rw [h1, Fin.val_add, h1val]
      · intro h
        have h1 : y = x + 1 := by
          apply Fin.ext
          rw [Fin.val_add, h1val]
          exact h.symm
        rw [h1, add_sub_cancel_left, h1val]
    rw [hstep b a, hstep a b, or_comm]
  refine ⟨⟨⟨fun i => L.get i, fun i j hij => hnodup.get_inj_iff.mp hij⟩, ?_⟩⟩
  intro a b
  rw [hfin_adj]
  constructor
  · exact hchord a b
  · rintro (h | h)
    · have hb : b = ⟨(a.1 + 1) % L.length, Nat.mod_lt _ hpos⟩ := Fin.ext h.symm
      rw [hb]; exact hadj a
    · have ha : a = ⟨(b.1 + 1) % L.length, Nat.mod_lt _ hpos⟩ := Fin.ext h.symm
      rw [ha]; exact (hadj b).symm

/-- Prefix/suffix split of a walk at any index in its support. -/
lemma walk_split_at_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ i : Fin p.support.length,
      ∃ (q₁ : G.Walk u (p.support.get i)) (q₂ : G.Walk (p.support.get i) v),
        q₁.length = i.1 ∧ q₂.length = p.length - i.1 := by
  intro ⟨idx, hidx⟩
  induction p generalizing idx with
  | nil =>
    have : idx = 0 := by simp at hidx; omega
    subst this
    exact ⟨.nil, .nil, rfl, rfl⟩
  | @cons a b c hab p' ih =>
    cases idx with
    | zero =>
      exact ⟨.nil, .cons hab p', rfl, by simp⟩
    | succ k =>
      have hk : k < p'.support.length := by
        simp only [Walk.support_cons, List.length_cons] at hidx
        omega
      obtain ⟨q₁, q₂, h1, h2⟩ := ih k hk
      refine ⟨.cons hab q₁, q₂, by simp [h1], ?_⟩
      change q₂.length = (Walk.cons hab p').length - (k + 1)
      simp only [Walk.length_cons]
      rw [h2]
      dsimp only
      omega

/-- Shortest-walk properties: if a walk `p` in `G.induce C` has minimum length among all walks
from a vertex in `A` to a vertex in `B`, then `p` is a chordless path, only its start is in `A`,
and only its end is in `B`. -/
lemma shortest_walk_properties [Fintype V] {G : SimpleGraph V} {C : Set V}
    {A B : Set ↑C} {u v : ↑C} (p : (G.induce C).Walk u v)
    (hu : u ∈ A) (hv : v ∈ B)
    (hmin : ∀ (u' v' : ↑C) (q : (G.induce C).Walk u' v'), u' ∈ A → v' ∈ B → p.length ≤ q.length) :
    p.support.Nodup ∧
    (∀ i : Fin p.support.length, (p.support.get i) ∈ A → i.1 = 0) ∧
    (∀ i : Fin p.support.length, (p.support.get i) ∈ B → i.1 + 1 = p.support.length) ∧
    (∀ i j : Fin p.support.length, G.Adj (p.support.get i).1 (p.support.get j).1 →
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
  classical
  have hlen_supp : p.support.length = p.length + 1 := p.length_support
  have hA_only : ∀ i : Fin p.support.length, p.support.get i ∈ A → i.1 = 0 := by
    intro i hiA
    obtain ⟨_, q₂, _, h2⟩ := walk_split_at_support p i
    have hle := hmin _ _ q₂ hiA hv
    omega
  have hB_only : ∀ i : Fin p.support.length, p.support.get i ∈ B → i.1 + 1 = p.support.length := by
    intro i hiB
    obtain ⟨q₁, _, h1, _⟩ := walk_split_at_support p i
    have hle := hmin _ _ q₁ hu hiB
    omega
  have hno_jump : ∀ i j : Fin p.support.length, i.1 < j.1 →
      (p.support.get i = p.support.get j → False) ∧
      (G.Adj (p.support.get i).1 (p.support.get j).1 → i.1 + 1 = j.1) := by
    intro i j hij
    obtain ⟨q₁, _, hq₁, _⟩ := walk_split_at_support p i
    obtain ⟨_, q₂, _, hq₂⟩ := walk_split_at_support p j
    constructor
    · intro heq
      let q_short : (G.induce C).Walk u v := q₁.append (heq ▸ q₂)
      have hlen_cast : ∀ {a b : ↑C} (h : a = b) (q : (G.induce C).Walk b v),
          (h ▸ q : (G.induce C).Walk a v).length = q.length := by
        rintro a _ rfl q; rfl
      have hlen_short : q_short.length = i.1 + (p.length - j.1) := by
        dsimp [q_short]
        rw [Walk.length_append, hq₁, hlen_cast heq q₂, hq₂]
      have hle := hmin _ _ q_short hu hv
      omega
    · intro hadj
      have hadj' : (G.induce C).Adj (p.support.get i) (p.support.get j) := hadj
      let q_short : (G.induce C).Walk u v := q₁.append (.cons hadj' q₂)
      have hlen_short : q_short.length = i.1 + 1 + (p.length - j.1) := by
        dsimp [q_short]
        rw [Walk.length_append, Walk.length_cons, hq₁, hq₂]
        omega
      have hle := hmin _ _ q_short hu hv
      omega
  have hnodup : p.support.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hno_jump i j hlt).1 heq
    · exact (hno_jump j i hgt).1 heq.symm
  have hchord : ∀ i j : Fin p.support.length, G.Adj (p.support.get i).1 (p.support.get j).1 →
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j hadj
    have hne : i.1 ≠ j.1 := by
      intro heq
      have : i = j := Fin.ext heq
      rw [this] at hadj
      exact hadj.ne rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ((hno_jump i j hlt).2 hadj)
    · exact Or.inr ((hno_jump j i hgt).2 hadj.symm)
  exact ⟨hnodup, hA_only, hB_only, hchord⟩

/-- Helper: every consecutive pair in `p.support` is adjacent in `G`. -/
lemma walk_support_get_adj {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj (p.support.get ⟨i, by omega⟩) (p.support.get ⟨i + 1, hi⟩) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons a b c hab p' ih =>
    cases i with
    | zero =>
      cases p' with
      | nil => exact hab
      | cons _ _ => exact hab
    | succ k =>
      have hk : k + 1 < p'.support.length := by
        simp only [Walk.support_cons, List.length_cons] at hi
        omega
      exact ih k hk

/-- **Dirac's Minimal Separator Theorem (1961)**:
In a finite chordal graph `G`, every inclusion-minimal `a`-`b` separator `S` is a clique. -/
theorem isClique_of_isMinimalSeparator [Fintype V] {G : SimpleGraph V} (hG : IsChordal G)
    {a b : V} {S : Set V} (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ)
    (hsep : ¬ (G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (hmin : ∀ x ∈ S, (G.induce (S \ {x})ᶜ).Reachable
      ⟨a, fun h => ha h.1⟩ ⟨b, fun h => hb h.1⟩) :
    G.IsClique S := by
  classical
  set Ca : Set V := {z | ∃ hz : z ∈ Sᶜ, (G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨z, hz⟩}
  set Cb : Set V := {z | ∃ hz : z ∈ Sᶜ, (G.induce Sᶜ).Reachable ⟨b, hb⟩ ⟨z, hz⟩}
  have hCa_sub : Ca ⊆ Sᶜ := fun _ ⟨hz, _⟩ => hz
  have hCb_sub : Cb ⊆ Sᶜ := fun _ ⟨hz, _⟩ => hz
  have hdisj_ab : Disjoint Ca Cb := by
    rw [Set.disjoint_left]
    rintro z ⟨_, haz⟩ ⟨_, hbz⟩
    exact hsep (haz.trans hbz.symm)
  have hno_edge_ab : ∀ u ∈ Ca, ∀ w ∈ Cb, ¬ G.Adj u w := by
    rintro u ⟨huS, hau⟩ w ⟨hwS, hbw⟩ huw
    exact hsep ((hau.trans (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u, huS⟩ ⟨w, hwS⟩ from huw))).trans hbw.symm)
  have hnbr_Ca_Cb : ∀ x ∈ S, (∃ u ∈ Ca, G.Adj x u) ∧ (∃ w ∈ Cb, G.Adj x w) := by
    intro x hxS
    obtain ⟨q⟩ := hmin x hxS
    have hx_in : (⟨x, fun h => h.2 rfl⟩ : ↑(S \ {x})ᶜ) ∈ q.support := by
      by_contra hnot
      have lift : ∀ {p₁ p₂ : ↑(S \ {x})ᶜ} (r : (G.induce (S \ {x})ᶜ).Walk p₁ p₂),
          (∀ z ∈ r.support, z.1 ≠ x) →
          ∃ (h1 : p₁.1 ∈ Sᶜ) (h2 : p₂.1 ∈ Sᶜ), (G.induce Sᶜ).Reachable ⟨p₁.1, h1⟩ ⟨p₂.1, h2⟩ := by
        intro p₁ p₂ r hr
        induction r with
        | @nil u =>
          have hp : u.1 ∈ Sᶜ := fun hS => u.2 ⟨hS, hr u (by simp [Walk.support_nil])⟩
          exact ⟨hp, hp, Reachable.refl _⟩
        | @cons u₁ u₂ u₃ hu₁₂ r' ih =>
          have hu₁ : u₁.1 ∈ Sᶜ := fun hS => u₁.2 ⟨hS, hr u₁ (by simp [Walk.support_cons])⟩
          obtain ⟨hu₂, hu₃, hreach⟩ := ih (fun z hz => hr z (by simp [hz]))
          exact ⟨hu₁, hu₃, (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ from hu₁₂)).trans hreach⟩
      have havoid : ∀ z ∈ q.support, z.1 ≠ x := by
        intro z hz hzx
        have hzeq : z = ⟨x, fun h => h.2 rfl⟩ := Subtype.ext hzx
        exact hnot (hzeq ▸ hz)
      obtain ⟨_, _, hr⟩ := lift q havoid
      exact hsep hr
    have hfind : ∀ {p₁ p₂ : ↑(S \ {x})ᶜ} (r : (G.induce (S \ {x})ᶜ).Walk p₁ p₂),
        (hp₁ : p₁.1 ∈ Sᶜ) → p₂.1 = x →
        ∃ u : V, ∃ hu : u ∈ Sᶜ, (G.induce Sᶜ).Reachable ⟨p₁.1, hp₁⟩ ⟨u, hu⟩ ∧ G.Adj x u := by
      intro p₁ p₂ r
      induction r with
      | nil =>
        intro hp₁ hp₂
        rw [← hp₂] at hxS
        exact absurd hxS hp₁
      | @cons u₁ u₂ u₃ hu₁₂ r' ih =>
        intro hu₁ hu₃
        by_cases hu₂x : u₂.1 = x
        · have h1 : G.Adj u₂.1 u₁.1 := hu₁₂.symm
          rw [hu₂x] at h1
          exact ⟨u₁.1, hu₁, Reachable.refl _, h1⟩
        · have hu₂S : u₂.1 ∈ Sᶜ := fun hS => u₂.2 ⟨hS, hu₂x⟩
          obtain ⟨u, hu, hreach, hxu⟩ := ih hu₂S hu₃
          exact ⟨u, hu, (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂S⟩ from hu₁₂)).trans hreach, hxu⟩
    have q₁ := q.takeUntil ⟨x, fun h => h.2 rfl⟩ hx_in
    have q₂ := (q.dropUntil ⟨x, fun h => h.2 rfl⟩ hx_in).reverse
    obtain ⟨u, huS, hau, hxu⟩ := hfind q₁ ha rfl
    obtain ⟨w, hwS, hbw, hxw⟩ := hfind q₂ hb rfl
    exact ⟨⟨u, ⟨huS, hau⟩, hxu⟩, ⟨w, ⟨hwS, hbw⟩, hxw⟩⟩
  intro x hxS y hyS hxy_ne
  by_contra hxy_nadj
  obtain ⟨⟨ua, huaCa, hxua⟩, ⟨ub, hubCb, hxub⟩⟩ := hnbr_Ca_Cb x hxS
  obtain ⟨⟨wa, hwaCa, hywa⟩, ⟨wb, hwbCb, hywb⟩⟩ := hnbr_Ca_Cb y hyS
  have lift_comp : ∀ {C : Set V} (hC : IsClosedIn G S C) {u₁ u₂ : ↑Sᶜ}
      (r : (G.induce Sᶜ).Walk u₁ u₂) (hu₁ : u₁.1 ∈ C),
      (G.induce C).Reachable ⟨u₁.1, hu₁⟩ ⟨u₂.1, walk_stays_in_closed hC r hu₁⟩ := by
    intro C hC u₁ u₂ r hu₁
    induction r with
    | nil => exact Reachable.refl _
    | @cons p₁ p₂ p₃ hp₁₂ r' ih =>
      have hp₂ : p₂.1 ∈ C := hC.2 p₁.1 hu₁ p₂.1 p₂.2 hp₁₂
      exact (Adj.reachable (show (G.induce C).Adj ⟨p₁.1, hu₁⟩ ⟨p₂.1, hp₂⟩ from hp₁₂)).trans (ih hp₂)
  have hCa_cl : IsClosedIn G S Ca :=
    ⟨hCa_sub, fun z ⟨hzS, haz⟩ z' hz' hzz' => ⟨hz', haz.trans (Adj.reachable hzz')⟩⟩
  have hCb_cl : IsClosedIn G S Cb :=
    ⟨hCb_sub, fun z ⟨hzS, hbz⟩ z' hz' hzz' => ⟨hz', hbz.trans (Adj.reachable hzz')⟩⟩
  let Aa : Set ↑Ca := {z | G.Adj x z.1}
  let Ba : Set ↑Ca := {z | G.Adj y z.1}
  have hex_Pa : ∃ n : ℕ, ∃ (u₁ u₂ : ↑Ca) (p : (G.induce Ca).Walk u₁ u₂), u₁ ∈ Aa ∧ u₂ ∈ Ba ∧ p.length = n := by
    obtain ⟨ra⟩ := huaCa.2.symm.trans hwaCa.2
    obtain ⟨pa⟩ := lift_comp hCa_cl ra huaCa
    exact ⟨pa.length, ⟨ua, huaCa⟩, ⟨wa, hwaCa⟩, pa, hxua, hywa, rfl⟩
  let na := Nat.find hex_Pa
  obtain ⟨ua', wa', Pa, hua'A, hwa'B, hPa_len⟩ := Nat.find_spec hex_Pa
  have hPa_min : ∀ (u' v' : ↑Ca) (q : (G.induce Ca).Walk u' v'), u' ∈ Aa → v' ∈ Ba → Pa.length ≤ q.length := by
    intro u' v' q hu' hv'
    rw [hPa_len]
    exact Nat.find_min' hex_Pa ⟨u', v', q, hu', hv', rfl⟩
  obtain ⟨hPa_nodup, hPa_A, hPa_B, hPa_chord⟩ := shortest_walk_properties Pa hua'A hwa'B hPa_min
  let Ab : Set ↑Cb := {z | G.Adj y z.1}
  let Bb : Set ↑Cb := {z | G.Adj x z.1}
  have hex_Pb : ∃ n : ℕ, ∃ (u₁ u₂ : ↑Cb) (p : (G.induce Cb).Walk u₁ u₂), u₁ ∈ Ab ∧ u₂ ∈ Bb ∧ p.length = n := by
    obtain ⟨rb⟩ := hwbCb.2.symm.trans hubCb.2
    obtain ⟨pb⟩ := lift_comp hCb_cl rb hwbCb
    exact ⟨pb.length, ⟨wb, hwbCb⟩, ⟨ub, hubCb⟩, pb, hywb, hxub, rfl⟩
  let nb := Nat.find hex_Pb
  obtain ⟨wb', ub', Pb, hwb'A, hub'B, hPb_len⟩ := Nat.find_spec hex_Pb
  have hPb_min : ∀ (u' v' : ↑Cb) (q : (G.induce Cb).Walk u' v'), u' ∈ Ab → v' ∈ Bb → Pb.length ≤ q.length := by
    intro u' v' q hu' hv'
    rw [hPb_len]
    exact Nat.find_min' hex_Pb ⟨u', v', q, hu', hv', rfl⟩
  obtain ⟨hPb_nodup, hPb_A, hPb_B, hPb_chord⟩ := shortest_walk_properties Pb hwb'A hub'B hPb_min
  let La : List V := Pa.support.map Subtype.val
  let Lb : List V := Pb.support.map Subtype.val
  let L : List V := [x] ++ La ++ [y] ++ Lb
  have hLa_eq : La.length = Pa.support.length := List.length_map _
  have hLb_eq : Lb.length = Pb.support.length := List.length_map _
  have hLa_len : 1 ≤ La.length := by simp [La]
  have hLb_len : 1 ≤ Lb.length := by simp [Lb]
  have hL_len : L.length = 1 + La.length + 1 + Lb.length := by simp [L]; omega
  have hL_ge4 : 4 ≤ L.length := by omega
  have hLa_mem : ∀ z ∈ La, z ∈ Ca := by
    intro z hz; rcases List.mem_map.mp hz with ⟨⟨w, hw⟩, _, rfl⟩; exact hw
  have hLb_mem : ∀ z ∈ Lb, z ∈ Cb := by
    intro z hz; rcases List.mem_map.mp hz with ⟨⟨w, hw⟩, _, rfl⟩; exact hw
  have hL_nodup : L.Nodup := by
    have hLa_nd : La.Nodup := hPa_nodup.map Subtype.val_injective
    have hLb_nd : Lb.Nodup := hPb_nodup.map Subtype.val_injective
    have h1 : ([x] ++ La).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_singleton x, hLa_nd, ?_⟩
      rintro a ha b hb rfl
      rw [List.mem_singleton] at ha
      exact (hCa_sub (hLa_mem a hb)) (ha ▸ hxS)
    have h2 : ([x] ++ La ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨h1, List.nodup_singleton y, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      have hay : a = y := hab.trans hb
      rcases List.mem_append.mp ha with ha | ha
      · rw [List.mem_singleton] at ha; exact hxy_ne (ha.symm.trans hay)
      · exact (hCa_sub (hLa_mem a ha)) (hay ▸ hyS)
    rw [show L = ([x] ++ La ++ [y]) ++ Lb from rfl, List.nodup_append]
    refine ⟨h2, hLb_nd, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rw [List.mem_singleton] at ha; exact (hCb_sub (hLb_mem a hb)) (ha ▸ hxS)
      · exact Set.disjoint_left.mp hdisj_ab (hLa_mem a ha) (hLb_mem a hb)
    · rw [List.mem_singleton] at ha; exact (hCb_sub (hLb_mem a hb)) (ha ▸ hyS)
  have hget_0 : L.get ⟨0, by omega⟩ = x := by simp [L]
  have hget_La : ∀ k (hk : k < La.length),
      L.get ⟨1 + k, by omega⟩ = (Pa.support.get ⟨k, by omega⟩).1 := by
    intro k hk
    change (([x] ++ La ++ [y]) ++ Lb)[1 + k]'(by simp; omega) = (Pa.support[k]'(by omega)).1
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by simp)]
    simp [La]
  have hget_y : L.get ⟨1 + La.length, by omega⟩ = y := by
    change (([x] ++ La ++ [y]) ++ Lb)[1 + La.length]'(by simp; omega) = y
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by simp)]
    simp
  have hget_Lb : ∀ k (hk : k < Lb.length),
      L.get ⟨1 + La.length + 1 + k, by omega⟩ = (Pb.support.get ⟨k, by omega⟩).1 := by
    intro k hk
    change (([x] ++ La ++ [y]) ++ Lb)[1 + La.length + 1 + k]'(by simp; omega) = (Pb.support[k]'(by omega)).1
    rw [List.getElem_append_right (by simp; omega)]
    simp only [Lb, List.getElem_map]
    congr 2
    simp only [List.length_append, List.length_singleton]
    omega
  have hadj_L : ∀ i : Fin L.length,
      G.Adj (L.get i) (L.get ⟨(i.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩) := by
    intro ⟨idx, hidx⟩
    by_cases h0 : idx = 0
    · subst h0
      have hm1 : (0 + 1) % L.length = 1 + 0 := by rw [Nat.mod_eq_of_lt (by omega)]
      have h1 : L.get ⟨(0 + 1) % L.length, Nat.mod_lt _ (by omega)⟩ = L.get ⟨1 + 0, by omega⟩ :=
        congrArg L.get (Fin.ext hm1)
      rw [hget_0, h1, hget_La 0 (by omega)]
      have hhead : Pa.support.get ⟨0, by omega⟩ = ua' := by cases Pa <;> rfl
      rw [hhead]; exact hua'A
    · by_cases h1 : idx < 1 + La.length
      · have hk : idx - 1 < La.length := by omega
        have hi_eq : L.get ⟨idx, hidx⟩ = L.get ⟨1 + (idx - 1), by omega⟩ :=
          congrArg L.get (Fin.ext (by dsimp; omega))
        rw [hi_eq, hget_La (idx - 1) hk]
        by_cases hlast : idx + 1 = 1 + La.length
        · have hm2 : (idx + 1) % L.length = 1 + La.length := by rw [hlast, Nat.mod_eq_of_lt (by omega)]
          have h2 : L.get ⟨(idx + 1) % L.length, Nat.mod_lt _ (by omega)⟩ = L.get ⟨1 + La.length, by omega⟩ :=
            congrArg L.get (Fin.ext hm2)
          rw [h2, hget_y]
          have htail : Pa.support.get ⟨idx - 1, by omega⟩ = wa' := by
            have hlast' : idx - 1 = Pa.support.length - 1 := by omega
            have := Pa.getLast_support
            rw [List.getLast_eq_getElem] at this
            simpa [hlast'] using this
          rw [htail]; exact hwa'B.symm
        · have hk' : idx < La.length := by omega
          have hm2 : (idx + 1) % L.length = 1 + idx := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h2 : L.get ⟨(idx + 1) % L.length, Nat.mod_lt _ (by omega)⟩ = L.get ⟨1 + idx, by omega⟩ :=
            congrArg L.get (Fin.ext hm2)
          rw [h2, hget_La idx hk']
          have hstep := walk_support_get_adj Pa (idx - 1) (by omega)
          have hidx_eq : idx - 1 + 1 = idx := by omega
          simpa [hidx_eq] using hstep
      · by_cases h2 : idx = 1 + La.length
        · subst h2
          have hm3 : (1 + La.length + 1) % L.length = 1 + La.length + 1 + 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]
          have h3 : L.get ⟨(1 + La.length + 1) % L.length, Nat.mod_lt _ (by omega)⟩ =
              L.get ⟨1 + La.length + 1 + 0, by omega⟩ := congrArg L.get (Fin.ext hm3)
          rw [hget_y, h3, hget_Lb 0 (by omega)]
          have hhead : Pb.support.get ⟨0, by omega⟩ = wb' := by cases Pb <;> rfl
          rw [hhead]; exact hwb'A
        · have hk : idx - (1 + La.length + 1) < Lb.length := by omega
          have hi_eq : L.get ⟨idx, hidx⟩ = L.get ⟨1 + La.length + 1 + (idx - (1 + La.length + 1)), by omega⟩ :=
            congrArg L.get (Fin.ext (by dsimp; omega))
          rw [hi_eq, hget_Lb _ hk]
          by_cases hlast : idx + 1 = L.length
          · have hm4 : (idx + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
            have h4 : L.get ⟨(idx + 1) % L.length, Nat.mod_lt _ (by omega)⟩ = L.get ⟨0, by omega⟩ :=
              congrArg L.get (Fin.ext hm4)
            rw [h4, hget_0]
            have htail : Pb.support.get ⟨idx - (1 + La.length + 1), by omega⟩ = ub' := by
              have hlast' : idx - (1 + La.length + 1) = Pb.support.length - 1 := by omega
              have := Pb.getLast_support
              rw [List.getLast_eq_getElem] at this
              simpa [hlast'] using this
            rw [htail]; exact hub'B.symm
          · have hk' : idx - (1 + La.length + 1) + 1 < Lb.length := by omega
            have hm4 : (idx + 1) % L.length = 1 + La.length + 1 + (idx - (1 + La.length + 1) + 1) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have h4 : L.get ⟨(idx + 1) % L.length, Nat.mod_lt _ (by omega)⟩ =
                L.get ⟨1 + La.length + 1 + (idx - (1 + La.length + 1) + 1), by omega⟩ :=
              congrArg L.get (Fin.ext hm4)
            rw [h4, hget_Lb _ hk']
            exact walk_support_get_adj Pb (idx - (1 + La.length + 1)) (by omega)
  have hchord_L : ∀ i j : Fin L.length, G.Adj (L.get i) (L.get j) →
      (i.1 + 1) % L.length = j.1 ∨ (j.1 + 1) % L.length = i.1 := by
    have hcase : ∀ i j : Fin L.length, i.1 < j.1 → G.Adj (L.get i) (L.get j) →
        (i.1 + 1) % L.length = j.1 ∨ (j.1 + 1) % L.length = i.1 := by
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij hadj
      dsimp only at hij ⊢
      by_cases hi0 : i = 0
      · subst hi0
        rw [hget_0] at hadj
        by_cases hj1 : j < 1 + La.length
        · have hj' : j - 1 < La.length := by omega
          rw [show L.get ⟨j, hj⟩ = L.get ⟨1 + (j - 1), by omega⟩ from congrArg L.get (Fin.ext (by dsimp; omega)),
              hget_La (j - 1) hj'] at hadj
          have h0 := hPa_A ⟨j - 1, by omega⟩ hadj
          dsimp only at h0
          left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hj2 : j = 1 + La.length
          · subst hj2; rw [hget_y] at hadj; exact absurd hadj hxy_nadj
          · have hj' : j - (1 + La.length + 1) < Lb.length := by omega
            rw [show L.get ⟨j, hj⟩ = L.get ⟨1 + La.length + 1 + (j - (1 + La.length + 1)), by omega⟩
                  from congrArg L.get (Fin.ext (by dsimp; omega)),
                hget_Lb _ hj'] at hadj
            have hlast := hPb_B ⟨j - (1 + La.length + 1), by omega⟩ hadj
            dsimp only at hlast
            right
            have hj_last : j + 1 = L.length := by omega
            rw [hj_last, Nat.mod_self]
      · by_cases hi1 : i < 1 + La.length
        · have hi' : i - 1 < La.length := by omega
          rw [show L.get ⟨i, hi⟩ = L.get ⟨1 + (i - 1), by omega⟩ from congrArg L.get (Fin.ext (by dsimp; omega)),
              hget_La (i - 1) hi'] at hadj
          by_cases hj1 : j < 1 + La.length
          · have hj' : j - 1 < La.length := by omega
            rw [show L.get ⟨j, hj⟩ = L.get ⟨1 + (j - 1), by omega⟩ from congrArg L.get (Fin.ext (by dsimp; omega)),
                hget_La (j - 1) hj'] at hadj
            rcases hPa_chord ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ hadj with h | h
            · dsimp only at h; left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · dsimp only at h; omega
          · by_cases hj2 : j = 1 + La.length
            · subst hj2; rw [hget_y] at hadj
              have hlast := hPa_B ⟨i - 1, by omega⟩ hadj.symm
              dsimp only at hlast
              left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have hj' : j - (1 + La.length + 1) < Lb.length := by omega
              rw [show L.get ⟨j, hj⟩ = L.get ⟨1 + La.length + 1 + (j - (1 + La.length + 1)), by omega⟩
                    from congrArg L.get (Fin.ext (by dsimp; omega)),
                  hget_Lb _ hj'] at hadj
              exact absurd hadj (hno_edge_ab _ (Pa.support.get ⟨i - 1, by omega⟩).2
                _ (Pb.support.get ⟨j - (1 + La.length + 1), by omega⟩).2)
        · by_cases hi2 : i = 1 + La.length
          · subst hi2; rw [hget_y] at hadj
            have hj' : j - (1 + La.length + 1) < Lb.length := by omega
            rw [show L.get ⟨j, hj⟩ = L.get ⟨1 + La.length + 1 + (j - (1 + La.length + 1)), by omega⟩
                  from congrArg L.get (Fin.ext (by dsimp; omega)),
                hget_Lb _ hj'] at hadj
            have h0 := hPb_A ⟨j - (1 + La.length + 1), by omega⟩ hadj
            dsimp only at h0
            left; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hi' : i - (1 + La.length + 1) < Lb.length := by omega
            have hj' : j - (1 + La.length + 1) < Lb.length := by omega
            rw [show L.get ⟨i, hi⟩ = L.get ⟨1 + La.length + 1 + (i - (1 + La.length + 1)), by omega⟩
                  from congrArg L.get (Fin.ext (by dsimp; omega)),
                hget_Lb _ hi',
                show L.get ⟨j, hj⟩ = L.get ⟨1 + La.length + 1 + (j - (1 + La.length + 1)), by omega⟩
                  from congrArg L.get (Fin.ext (by dsimp; omega)),
                hget_Lb _ hj'] at hadj
            rcases hPb_chord ⟨i - (1 + La.length + 1), by omega⟩
                ⟨j - (1 + La.length + 1), by omega⟩ hadj with h | h
            · dsimp only at h; left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · dsimp only at h; omega
    intro i j hadj
    have hne : i.1 ≠ j.1 := fun h => hadj.ne (congrArg L.get (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcase i j hlt hadj
    · exact (hcase j i hgt hadj.symm).symm
  exact hG L.length hL_ge4 (isIndContained_cycleGraph_of_list L hL_ge4 hL_nodup hadj_L hchord_L)

/-- **Dirac's Theorem (1961)**:
Every finite non-complete chordal graph contains two non-adjacent simplicial vertices. -/
theorem exists_two_nonadj_simplicial :
    ∀ (n : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsChordal G →
      (∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) →
      ∃ s₁ s₂ : V, s₁ ≠ s₂ ∧ ¬ G.Adj s₁ s₂ ∧ IsSimplicial G s₁ ∧ IsSimplicial G s₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard hG ⟨a, b, hab_ne, hab_nadj⟩
    classical
    have hex_sep : ∃ k : ℕ, ∃ (S : Finset V) (ha : a ∉ S) (hb : b ∉ S),
        ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ∧
        S.card = k := by
      let S0 : Finset V := Finset.univ.erase a |>.erase b
      have ha0 : a ∉ S0 := by simp [S0, hab_ne]
      have hb0 : b ∉ S0 := by simp [S0]
      refine ⟨S0.card, S0, ha0, hb0, ?_, rfl⟩
      rintro ⟨p⟩
      cases p with
      | nil => exact hab_ne rfl
      | @cons u₁ u₂ u₃ hu₁₂ _ =>
        have hu₂ : u₂.1 = a ∨ u₂.1 = b := by
          have := u₂.2
          simp only [S0, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, mem_compl_iff,
            and_true, not_and, not_not] at this
          tauto
        rcases hu₂ with h2 | h2
        · exact hu₁₂.ne (Subtype.ext h2.symm)
        · exact hab_nadj (h2 ▸ hu₁₂)
    let k := Nat.find hex_sep
    obtain ⟨S, haS, hbS, hsep, hScard⟩ := Nat.find_spec hex_sep
    have hS_min : ∀ x ∈ (S : Set V), (G.induce ((S : Set V) \ {x})ᶜ).Reachable
        ⟨a, fun h => haS h.1⟩ ⟨b, fun h => hbS h.1⟩ := by
      intro x hxS
      by_contra hnot
      have hcard_lt : (S.erase x).card < k := by
        dsimp only [k]; rw [← hScard]; exact Finset.card_erase_lt_of_mem hxS
      have hcoe : ((S.erase x : Finset V) : Set V) = (S : Set V) \ {x} := by simp
      have ha' : a ∉ S.erase x := fun h => haS (Finset.mem_of_mem_erase h)
      have hb' : b ∉ S.erase x := fun h => hbS (Finset.mem_of_mem_erase h)
      have hsep' : ¬ (G.induce (S.erase x : Set V)ᶜ).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
        rintro ⟨p⟩
        let emb : (G.induce (S.erase x : Set V)ᶜ) →g (G.induce ((S : Set V) \ {x})ᶜ) :=
          { toFun := fun z => ⟨z.1, by rw [← hcoe]; exact z.2⟩, map_rel' := fun h => h }
        exact hnot ⟨p.map emb⟩
      exact Nat.find_min hex_sep hcard_lt ⟨S.erase x, ha', hb', hsep', rfl⟩
    have hS_clique : G.IsClique (S : Set V) :=
      isClique_of_isMinimalSeparator hG haS hbS hsep hS_min
    set Ca : Set V := {z | ∃ hz : z ∈ (S : Set V)ᶜ, (G.induce (S : Set V)ᶜ).Reachable ⟨a, haS⟩ ⟨z, hz⟩}
    set Cb : Set V := {z | ∃ hz : z ∈ (S : Set V)ᶜ, (G.induce (S : Set V)ᶜ).Reachable ⟨b, hbS⟩ ⟨z, hz⟩}
    have haCa : a ∈ Ca := ⟨haS, Reachable.refl _⟩
    have hbCb : b ∈ Cb := ⟨hbS, Reachable.refl _⟩
    have hdisj : Disjoint Ca Cb := by
      rw [Set.disjoint_left]; rintro z ⟨_, haz⟩ ⟨_, hbz⟩; exact hsep (haz.trans hbz.symm)
    have find_simp_in : ∀ (C : Set V) (c c0 : V),
        c ∈ C → c0 ∉ C ∪ (S : Set V) →
        (∀ x ∈ C, ∀ y : V, G.Adj x y → y ∈ C ∪ (S : Set V)) →
        ∃ s ∈ C, IsSimplicial G s := by
      intro C c c0 hc hc0 hclosed
      let U : Set V := C ∪ (S : Set V)
      have hcard_lt : Fintype.card ↑U < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun hsurj => by obtain ⟨⟨x, hx⟩, rfl⟩ := hsurj c0; exact hc0 hx)
      by_cases hcomp : ∀ x y : ↑U, x ≠ y → (G.induce U).Adj x y
      · refine ⟨c, hc, fun u hu v hv huv => ?_⟩
        have huU : u ∈ U := hclosed c hc u hu
        have hvU : v ∈ U := hclosed c hc v hv
        exact hcomp ⟨u, huU⟩ ⟨v, hvU⟩ (fun h => huv (congrArg Subtype.val h))
      · push Not at hcomp
        obtain ⟨u₁, u₂, hu_ne, hu_nadj⟩ := hcomp
        obtain ⟨s₁, s₂, hs_ne, hs_nadj, hs₁, hs₂⟩ :=
          ih (Fintype.card ↑U) hcard_lt (↑U) (G.induce U) rfl (hG.induce U) ⟨u₁, u₂, hu_ne, hu_nadj⟩
        have hex_in_C : ∃ s : ↑U, s.1 ∈ C ∧ IsSimplicial (G.induce U) s := by
          by_cases h1 : s₁.1 ∈ (S : Set V)
          · by_cases h2 : s₂.1 ∈ (S : Set V)
            · exfalso
              exact hs_nadj (hS_clique h1 h2 (fun h => hs_ne (Subtype.ext h)))
            · exact ⟨s₂, s₂.2.resolve_right h2, hs₂⟩
          · exact ⟨s₁, s₁.2.resolve_right h1, hs₁⟩
        obtain ⟨s, hsC, hs_simp⟩ := hex_in_C
        refine ⟨s.1, hsC, fun u hu v hv huv => ?_⟩
        have huU : u ∈ U := hclosed s.1 hsC u hu
        have hvU : v ∈ U := hclosed s.1 hsC v hv
        exact hs_simp (show (G.induce U).Adj s ⟨u, huU⟩ from hu)
          (show (G.induce U).Adj s ⟨v, hvU⟩ from hv)
          (fun h => huv (congrArg Subtype.val h))
    have hCa_closed : ∀ x ∈ Ca, ∀ y : V, G.Adj x y → y ∈ Ca ∪ (S : Set V) := by
      intro x ⟨hxS, hax⟩ y hxy
      by_cases hyS : y ∈ (S : Set V)
      · exact Or.inr hyS
      · exact Or.inl ⟨hyS, hax.trans (Adj.reachable (show (G.induce (S : Set V)ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy))⟩
    have hCb_closed : ∀ x ∈ Cb, ∀ y : V, G.Adj x y → y ∈ Cb ∪ (S : Set V) := by
      intro x ⟨hxS, hbx⟩ y hxy
      by_cases hyS : y ∈ (S : Set V)
      · exact Or.inr hyS
      · exact Or.inl ⟨hyS, hbx.trans (Adj.reachable (show (G.induce (S : Set V)ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy))⟩
    have hb_not_CaS : b ∉ Ca ∪ (S : Set V) := by
      rintro (hbCa | hbS')
      · exact Set.disjoint_left.mp hdisj hbCa hbCb
      · exact hbS hbS'
    have ha_not_CbS : a ∉ Cb ∪ (S : Set V) := by
      rintro (haCb | haS')
      · exact Set.disjoint_left.mp hdisj haCa haCb
      · exact haS haS'
    obtain ⟨s₁, hs₁Ca, hs₁⟩ := find_simp_in Ca a b haCa hb_not_CaS hCa_closed
    obtain ⟨s₂, hs₂Cb, hs₂⟩ := find_simp_in Cb b a hbCb ha_not_CbS hCb_closed
    have hne : s₁ ≠ s₂ := fun h => Set.disjoint_left.mp hdisj hs₁Ca (h ▸ hs₂Cb)
    have hnadj : ¬ G.Adj s₁ s₂ := fun h => by
      have h1 := hCa_closed s₁ hs₁Ca s₂ h
      rcases h1 with hCa2 | hS2
      · exact Set.disjoint_left.mp hdisj hCa2 hs₂Cb
      · exact hs₂Cb.1 hS2
    exact ⟨s₁, s₂, hne, hnadj, hs₁, hs₂⟩

/-- Every clique in a finite graph extends to a maximal clique. -/
lemma exists_maxClique_superset [Fintype V] (G : SimpleGraph V) {K : Set V} (hK : G.IsClique K) :
    ∃ Q : Set V, K ⊆ Q ∧ IsMaxClique G Q := by
  classical
  have hex : ∃ n : ℕ, ∃ Q : Finset V, K ⊆ (Q : Set V) ∧ G.IsClique (Q : Set V) ∧ Fintype.card V - Q.card = n :=
    ⟨Fintype.card V - K.toFinset.card, K.toFinset, by simp, by simpa using hK, rfl⟩
  let m := Nat.find hex
  obtain ⟨Q, hKQ, hQc, hQm⟩ := Nat.find_spec hex
  refine ⟨(Q : Set V), hKQ, hQc, fun Q' hQ'c hQQ' => ?_⟩
  apply Set.Subset.antisymm _ hQQ'
  intro x hxQ'
  by_contra hxQ
  have hxQ_not : x ∉ Q := hxQ
  have hQ1 : G.IsClique ((insert x Q : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    exact hQ'c.subset (Set.insert_subset hxQ' hQQ')
  have hcard_lt : Fintype.card V - (insert x Q).card < m := by
    dsimp only [m]
    rw [Finset.card_insert_of_notMem hxQ_not, ← hQm]
    have hle : Q.card + 1 ≤ Fintype.card V := by
      have : (insert x Q).card ≤ Fintype.card V := Finset.card_le_univ _
      rwa [Finset.card_insert_of_notMem hxQ_not] at this
    omega
  exact Nat.find_min hex hcard_lt ⟨insert x Q, hKQ.trans (by simp), hQ1, rfl⟩

/-- Deleting a simplicial vertex from a connected graph preserves connectedness. -/
lemma connected_induce_compl_simplicial {G : SimpleGraph V} (hconn : G.Connected)
    {s : V} (hs : IsSimplicial G s) (h2 : ∃ v : V, v ≠ s) :
    (G.induce ({s}ᶜ : Set V)).Connected := by
  have : Nonempty ↑({s}ᶜ : Set V) := by obtain ⟨v, hv⟩ := h2; exact ⟨⟨v, hv⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  obtain ⟨p⟩ := hconn u v
  have bypass : ∀ n : ℕ, ∀ {a b : V} (q : G.Walk a b), q.length = n →
      (ha : a ≠ s) → (hb : b ≠ s) →
      (G.induce ({s}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact Reachable.refl _
      | @cons _ y _ hxy q' =>
        by_cases hys : y = s
        · cases q' with
          | nil => exact absurd hys hb
          | @cons _ w _ hyw q'' =>
            have hsx : G.Adj s a := hys ▸ hxy.symm
            have hsw : G.Adj s w := hys ▸ hyw
            have hws : w ≠ s := hsw.ne'
            have hlen'' : q''.length < n := by simp at hlen; omega
            have hreach_wz := ih q''.length hlen'' q'' rfl hws hb
            by_cases haw : a = w
            · subst haw; exact hreach_wz
            · have haw_adj : G.Adj a w := hs hsx hsw haw
              exact (Adj.reachable (show (G.induce ({s}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨w, hws⟩ from haw_adj)).trans hreach_wz
        · have hlen' : q'.length < n := by simp at hlen; omega
          exact (Adj.reachable (show (G.induce ({s}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨y, hys⟩ from hxy)).trans
            (ih q'.length hlen' q' rfl hys hb)
  exact bypass p.length p rfl hu hv

/-- Attach a new leaf `none` to an existing node `i₀` in a graph `T`. -/
def attachLeafGraph {ι : Type*} (T : SimpleGraph ι) (i₀ : ι) : SimpleGraph (Option ι) where
  Adj a b := match a, b with
    | some x, some y => T.Adj x y
    | none, some y => y = i₀
    | some x, none => x = i₀
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    cases a with
    | none => exact h
    | some x => exact h.ne rfl⟩

/-- Helper: attaching a new leaf `none` to an existing node `i₀` in a tree produces a tree! -/
lemma isTree_attach_leaf {ι : Type*} (T : SimpleGraph ι) (hT : T.IsTree) (i₀ : ι) :
    (attachLeafGraph T i₀).IsTree := by
  classical
  let T' := attachLeafGraph T i₀
  change T'.IsTree
  have hconn : T'.Connected := by
    have : Nonempty (Option ι) := ⟨none⟩
    refine ⟨fun a b => ?_⟩
    have hnone_to : ∀ x : ι, T'.Reachable none (some x) := by
      intro x
      have h1 : T'.Adj none (some i₀) := rfl
      obtain ⟨p⟩ := hT.1 i₀ x
      have lift : ∀ {u v : ι} (q : T.Walk u v), T'.Reachable (some u) (some v) := by
        intro u v q
        induction q with
        | nil => exact Reachable.refl _
        | @cons u₁ u₂ u₃ hadj _ ih =>
          exact (Adj.reachable (show T'.Adj (some u₁) (some u₂) from hadj)).trans ih
      exact (Adj.reachable h1).trans (lift p)
    cases a with
    | none =>
      cases b with
      | none => exact Reachable.refl _
      | some y => exact hnone_to y
    | some x =>
      cases b with
      | none => exact (hnone_to x).symm
      | some y => exact (hnone_to x).symm.trans (hnone_to y)
  have hacyc : T'.IsAcyclic := by
    intro v p hp
    have hno_none : ∀ {u : Option ι} (c : T'.Walk u u), c.IsCycle → none ∉ c.support := by
      intro u c hc hmem
      have hc' : (c.rotate none hmem).IsCycle := hc.rotate hmem
      cases hc'_eq : c.rotate none hmem with
      | nil => exact hc'.ne_nil hc'_eq
      | @cons _ b _ hnb q =>
        rw [hc'_eq] at hc'
        cases b with
        | none => exact hnb
        | some j =>
          have hj : j = i₀ := hnb
          have hedge_to_none : ∀ {a₁ a₂ : Option ι} (r : T'.Walk a₁ a₂),
              a₂ = none → ¬ r.Nil → s(none, some i₀) ∈ r.edges := by
            intro a₁ a₂ r
            induction r with
            | nil => intro _ hr; exact absurd Walk.Nil.nil hr
            | @cons x y z hxy r' ih =>
              intro hz _
              cases r' with
              | nil =>
                subst hz
                cases x with
                | none => exact False.elim hxy
                | some y₀ =>
                  have hy₀ : y₀ = i₀ := hxy
                  subst hy₀
                  exact List.mem_singleton.mpr Sym2.eq_swap
              | cons h1 r'' =>
                exact List.mem_cons_of_mem _ (ih hz (fun h => by cases h))
          have hlast_in : s(none, some i₀) ∈ q.edges :=
            hedge_to_none q rfl (fun h => by cases h)
          have hnd := hc'.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 (hj ▸ hlast_in)
    have hvn : none ∉ p.support := hno_none p hp
    have hv_some : ∃ v₀ : ι, v = some v₀ := by
      cases v with
      | none => exact absurd (Walk.start_mem_support p) hvn
      | some v₀ => exact ⟨v₀, rfl⟩
    obtain ⟨v₀, rfl⟩ := hv_some
    let emb : T →g T' := { toFun := some, map_rel' := fun h => h }
    have lift_back : ∀ {a b : Option ι} (q : T'.Walk a b), none ∉ q.support →
        ∀ (a₀ b₀ : ι) (ha : a = some a₀) (hb : b = some b₀),
          ∃ q₀ : T.Walk a₀ b₀,
            q = ha.symm ▸ hb.symm ▸ (q₀.map emb) := by
      intro a b q
      induction q with
      | nil =>
        intro _ a₀ b₀ ha hb
        have hab : a₀ = b₀ := Option.some.inj (ha.symm.trans hb)
        subst hab; subst ha
        exact ⟨.nil, rfl⟩
      | @cons x y z hxy q' ih =>
        intro hq a₀ b₀ hx hz
        subst hx
        cases y with
        | none => exact absurd (by simp) hq
        | some y₀ =>
          obtain ⟨q₀, hq₀⟩ := ih (fun h => hq (by simp [h])) y₀ b₀ rfl hz
          subst hz
          exact ⟨.cons hxy q₀, by rw [hq₀]; rfl⟩
    obtain ⟨p₀, hp₀⟩ := lift_back p hvn v₀ v₀ rfl rfl
    have hp₀_cyc : p₀.IsCycle := by
      rw [hp₀] at hp
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have hnd := hp.edges_nodup
        rw [Walk.edges_map] at hnd
        exact List.Nodup.of_map _ hnd
      · rintro rfl
        exact hp.ne_nil rfl
      · have hnd := hp.support_nodup
        cases p₀ with
        | nil => exact absurd rfl hp.ne_nil
        | cons _ q =>
          simp only [Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map] at hnd
          exact List.Nodup.of_map _ hnd
    exact hT.isAcyclic p₀ hp₀_cyc
  exact ⟨hconn, hacyc⟩

/-- **Gavril's Clique Tree Theorem (1974)**:
Every finite nonempty connected chordal graph admits a clique tree. -/
theorem exists_cliqueTree :
    ∀ (n : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → Nonempty V → G.Connected → IsChordal G →
      Nonempty (CliqueTree G) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard hne hconn hG
    classical
    by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
    · -- Base case: G is complete! Single-node clique tree on Unit.
      have hU_max : IsMaxClique G (Finset.univ : Finset V) := by
        refine ⟨fun u _ v _ huv => hcomp u v huv, fun Q' _ hQ' => ?_⟩
        ext x; simp [hQ' (by simp)]
      refine ⟨{
        ι := Unit
        T := ⊥
        isTree := by
          refine ⟨⟨fun () () => Reachable.refl ()⟩, fun () p hp => ?_⟩
          cases p with
          | nil => exact hp.ne_nil rfl
          | cons hadj _ => exact hadj
        bag := fun () => Finset.univ
        bag_maxClique := fun () => hU_max
        bag_injective := fun () () _ => rfl
        bag_surjective := fun Q hQ => ⟨(), by
          have hsub : Q ⊆ (Finset.univ : Finset V) := by simp
          exact hQ.2 _ hU_max.1 hsub⟩
        running_intersection := fun {i j} p _ k _ v _ _ => by simp
      }⟩
    · -- Inductive step: G is non-complete, so by Dirac's theorem G has a simplicial vertex s!
      push Not at hcomp
      obtain ⟨s, s₂, hs_ne, _, hs, _⟩ := exists_two_nonadj_simplicial n V G hcard hG hcomp
      let U : Set V := {s}ᶜ
      let G' : SimpleGraph ↑U := G.induce U
      have hcard' : Fintype.card ↑U < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun hsurj => by obtain ⟨⟨x, hx⟩, hxs⟩ := hsurj s; exact hx hxs)
      have hne' : Nonempty ↑U := ⟨⟨s₂, hs_ne.symm⟩⟩
      have hconn' : G'.Connected := connected_induce_compl_simplicial hconn hs ⟨s₂, hs_ne.symm⟩
      have hG' : IsChordal G' := hG.induce U
      obtain ⟨CT'⟩ := ih (Fintype.card ↑U) hcard' (↑U) G' rfl hne' hconn' hG'
      let K : Set ↑U := {x | G.Adj s x.1}
      have hK_clique : G'.IsClique K := fun x hx y hy hxy =>
        hs hx hy (fun h => hxy (Subtype.ext h))
      let liftF : Finset ↑U → Finset V := fun B => B.map ⟨Subtype.val, Subtype.val_injective⟩
      have hmem_liftF : ∀ (B : Finset ↑U) (v : V),
          v ∈ liftF B ↔ ∃ hv : v ∈ U, (⟨v, hv⟩ : ↑U) ∈ B := by
        intro B v; simp [liftF]
      let Ns : Finset V := insert s (Finset.univ.filter fun v => G.Adj s v)
      have hNs_max : IsMaxClique G (Ns : Set V) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Ns, Finset.coe_insert, Finset.coe_filter, Finset.mem_univ, true_and,
            mem_insert_iff, mem_ofPred_eq] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact hy
          · exact hx.symm
          · exact hs hx hy hxy
        · intro Q' hQ' hsub
          apply Set.Subset.antisymm _ hsub
          intro x hxQ'
          by_cases hxs : x = s
          · subst hxs; simp [Ns]
          · have hsQ' : s ∈ Q' := hsub (by simp [Ns])
            have hsx : G.Adj s x := hQ' hsQ' hxQ' (Ne.symm hxs)
            simp [Ns, hsx]
      by_cases hKmax : IsMaxClique G' K
      · -- Case A: K = CT'.bag i₀ for a unique i₀! Replace bag i₀ by Ns = insert s (liftF (bag i₀)).
        obtain ⟨i₀, hi₀⟩ := CT'.bag_surjective K hKmax
        have hbag_i₀ : liftF (CT'.bag i₀) = Finset.univ.filter (fun v => G.Adj s v) := by
          ext v
          rw [hmem_liftF, Finset.mem_filter]
          constructor
          · rintro ⟨hv, hmem⟩
            have : (⟨v, hv⟩ : ↑U) ∈ K := by rw [← hi₀]; exact hmem
            exact ⟨Finset.mem_univ _, this⟩
          · rintro ⟨_, hsv⟩
            have hv : v ∈ U := hsv.ne'
            refine ⟨hv, ?_⟩
            have : (⟨v, hv⟩ : ↑U) ∈ K := hsv
            rw [← hi₀] at this
            exact this
        let newBag : CT'.ι → Finset V := fun i =>
          if i = i₀ then Ns else liftF (CT'.bag i)
        have hother_max : ∀ i, i ≠ i₀ → IsMaxClique G (liftF (CT'.bag i) : Set V) := by
          intro i hi_ne
          have hbi := CT'.bag_maxClique i
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            rw [Finset.mem_coe, hmem_liftF] at hx hy
            obtain ⟨hxU, hxB⟩ := hx
            obtain ⟨hyU, hyB⟩ := hy
            exact hbi.1 hxB hyB (fun h => hxy (congrArg Subtype.val h))
          · intro Q' hQ' hsub
            have hs_not : s ∉ Q' := by
              intro hsQ'
              have hsubK : (CT'.bag i : Set ↑U) ⊆ K := by
                intro x hxB
                have hxQ' : x.1 ∈ Q' := hsub (by rw [Finset.mem_coe, hmem_liftF]; exact ⟨x.2, hxB⟩)
                exact hQ' hsQ' hxQ' (Ne.symm x.2)
              have heqK : (CT'.bag i : Set ↑U) = K := (hbi.2 K hK_clique hsubK).symm
              have heq_bag : CT'.bag i = CT'.bag i₀ := by
                apply Finset.coe_injective; rw [heqK, hi₀]
              exact hi_ne (CT'.bag_injective heq_bag)
            let Q'' : Set ↑U := {x | x.1 ∈ Q'}
            have hQ''_cl : G'.IsClique Q'' := fun x hx y hy hxy => hQ' hx hy (fun h => hxy (Subtype.ext h))
            have hsub'' : (CT'.bag i : Set ↑U) ⊆ Q'' := fun x hx =>
              hsub (by rw [Finset.mem_coe, hmem_liftF]; exact ⟨x.2, hx⟩)
            have heq'' := hbi.2 Q'' hQ''_cl hsub''
            ext v
            rw [Finset.mem_coe, hmem_liftF]
            constructor
            · intro hvQ'
              have hvU : v ∈ U := fun hvs => hs_not (hvs ▸ hvQ')
              refine ⟨hvU, ?_⟩
              have : (⟨v, hvU⟩ : ↑U) ∈ Q'' := hvQ'
              rw [heq''] at this
              exact this
            · rintro ⟨hvU, hvB⟩
              exact hsub (by rw [Finset.mem_coe, hmem_liftF]; exact ⟨hvU, hvB⟩)
        refine ⟨{
          ι := CT'.ι
          T := CT'.T
          isTree := CT'.isTree
          bag := newBag
          bag_maxClique := fun i => by
            dsimp [newBag]; split_ifs with h
            · exact hNs_max
            · exact hother_max i h
          bag_injective := fun i j hij => by
            dsimp [newBag] at hij
            split_ifs at hij with hi hj hj
            · rw [hi, hj]
            · exfalso
              have hs_in : s ∈ liftF (CT'.bag j) := by rw [← hij]; simp [Ns]
              rw [hmem_liftF] at hs_in
              exact hs_in.1 rfl
            · exfalso
              have hs_in : s ∈ liftF (CT'.bag i) := by rw [hij]; simp [Ns]
              rw [hmem_liftF] at hs_in
              exact hs_in.1 rfl
            · apply CT'.bag_injective
              ext x
              have := congrArg (fun F => x.1 ∈ F) hij
              simpa [hmem_liftF, x.2] using this
          bag_surjective := fun Q hQ => by
            by_cases hsQ : s ∈ Q
            · refine ⟨i₀, ?_⟩
              have hsub : Q ⊆ (Ns : Set V) := by
                intro x hxQ
                by_cases hxs : x = s
                · subst hxs; simp [Ns]
                · simp [Ns, hQ.1 hsQ hxQ (Ne.symm hxs)]
              have heq := hQ.2 (Ns : Set V) hNs_max.1 hsub
              simpa [newBag] using heq
            · let Q' : Set ↑U := {x | x.1 ∈ Q}
              have hQ'_max : IsMaxClique G' Q' := by
                refine ⟨fun x hx y hy hxy => hQ.1 hx hy (fun h => hxy (Subtype.ext h)), ?_⟩
                intro R hR hsub
                let Rv : Set V := Subtype.val '' R
                have hRv_cl : G.IsClique Rv := by
                  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
                  exact hR hx hy (fun h => hxy (congrArg Subtype.val h))
                have hQRv : Q ⊆ Rv := fun v hvQ =>
                  ⟨⟨v, fun hvs => hsQ (hvs ▸ hvQ)⟩, hsub hvQ, rfl⟩
                have heq := hQ.2 Rv hRv_cl hQRv
                ext x
                constructor
                · intro hxR
                  have : x.1 ∈ Rv := ⟨x, hxR, rfl⟩
                  rw [heq] at this; exact this
                · exact fun hx => hsub hx
              obtain ⟨i, hi⟩ := CT'.bag_surjective Q' hQ'_max
              have hi_ne : i ≠ i₀ := by
                intro heq; subst heq
                have hsub : Q ⊆ (Ns : Set V) := by
                  intro v hvQ
                  have hvU : v ∈ U := fun hvs => hsQ (hvs ▸ hvQ)
                  have hmemK : (⟨v, hvU⟩ : ↑U) ∈ K := by rw [← hi₀, hi]; exact hvQ
                  have hsv : G.Adj s v := hmemK
                  simp [Ns, hsv]
                have heqQ := hQ.2 (Ns : Set V) hNs_max.1 hsub
                exact hsQ (heqQ ▸ by simp [Ns])
              refine ⟨i, ?_⟩
              simp only [newBag, hi_ne, ↓reduceIte]
              ext v
              rw [Finset.mem_coe, hmem_liftF]
              constructor
              · rintro ⟨hvU, hvB⟩
                have : (⟨v, hvU⟩ : ↑U) ∈ Q' := by rw [← hi]; exact hvB
                exact this
              · intro hvQ
                have hvU : v ∈ U := fun hvs => hsQ (hvs ▸ hvQ)
                refine ⟨hvU, ?_⟩
                have : (⟨v, hvU⟩ : ↑U) ∈ Q' := hvQ
                rw [← hi] at this; exact this
          running_intersection := fun {i j} p hp k hk v hvi hvj => by
            have hiff : ∀ r, v ∈ newBag r ↔
                (v = s ∧ r = i₀) ∨ (∃ hv : v ∈ U, (⟨v, hv⟩ : ↑U) ∈ CT'.bag r) := by
              intro r
              dsimp [newBag]
              split_ifs with hr
              · subst hr
                simp only [Ns, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                  and_true]
                constructor
                · rintro (rfl | hsv)
                  · exact Or.inl rfl
                  · right; refine ⟨hsv.ne', ?_⟩
                    have : (⟨v, hsv.ne'⟩ : ↑U) ∈ K := hsv
                    rwa [← hi₀] at this
                · rintro (rfl | ⟨hv, hmem⟩)
                  · exact Or.inl rfl
                  · right
                    have : (⟨v, hv⟩ : ↑U) ∈ K := by rwa [← hi₀]
                    exact this
              · rw [hmem_liftF]
                simp [hr]
            rw [hiff] at hvi hvj ⊢
            rcases hvi with ⟨hvs, hi_eq⟩ | ⟨hv, hvi'⟩
            · rcases hvj with ⟨_, hj_eq⟩ | ⟨hv, _⟩
              · have hij : i = j := hi_eq.trans hj_eq.symm
                have hk_eq : k = i₀ := by
                  cases p with
                  | nil =>
                    simp only [Walk.support_nil, List.mem_singleton] at hk
                    exact hk.trans hi_eq
                  | cons _ q =>
                    exfalso
                    have hnd := hp.support_nodup
                    rw [Walk.support_cons, List.nodup_cons] at hnd
                    exact hnd.1 (hij ▸ Walk.end_mem_support q)
                exact Or.inl ⟨hvs, hk_eq⟩
              · exact absurd hvs hv
            · rcases hvj with ⟨hvs, _⟩ | ⟨_, hvj'⟩
              · exact absurd hvs hv
              · exact Or.inr ⟨hv, CT'.running_intersection p hp k hk ⟨v, hv⟩ hvi' hvj'⟩
        }⟩
      · -- Case B: K is NOT a maximal clique of G'. Extend K to a maximal clique bag' i₀!
        obtain ⟨Q₀, hKQ₀, hQ₀_max⟩ := exists_maxClique_superset G' hK_clique
        obtain ⟨i₀, hi₀⟩ := CT'.bag_surjective Q₀ hQ₀_max
        have hK_sub_i₀ : K ⊆ (CT'.bag i₀ : Set ↑U) := by rw [hi₀]; exact hKQ₀
        have hK_ne_i₀ : K ≠ (CT'.bag i₀ : Set ↑U) := fun h => hKmax (h ▸ CT'.bag_maxClique i₀)
        -- Every bag i of CT' stays a maximal clique in G!
        have hall_max : ∀ i : CT'.ι, IsMaxClique G (liftF (CT'.bag i) : Set V) := by
          intro i
          have hbi := CT'.bag_maxClique i
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            rw [Finset.mem_coe, hmem_liftF] at hx hy
            obtain ⟨hxU, hxB⟩ := hx
            obtain ⟨hyU, hyB⟩ := hy
            exact hbi.1 hxB hyB (fun h => hxy (congrArg Subtype.val h))
          · intro Q' hQ' hsub
            have hs_not : s ∉ Q' := by
              intro hsQ'
              have hsubK : (CT'.bag i : Set ↑U) ⊆ K := by
                intro x hxB
                have hxQ' : x.1 ∈ Q' := hsub (by rw [Finset.mem_coe, hmem_liftF]; exact ⟨x.2, hxB⟩)
                exact hQ' hsQ' hxQ' (Ne.symm x.2)
              have heq_i₀ := hbi.2 (CT'.bag i₀ : Set ↑U) (CT'.bag_maxClique i₀).1 (hsubK.trans hK_sub_i₀)
              exact hK_ne_i₀ (Set.Subset.antisymm hK_sub_i₀ (heq_i₀ ▸ hsubK))
            let Q'' : Set ↑U := {x | x.1 ∈ Q'}
            have hQ''_cl : G'.IsClique Q'' := fun x hx y hy hxy => hQ' hx hy (fun h => hxy (Subtype.ext h))
            have hsub'' : (CT'.bag i : Set ↑U) ⊆ Q'' := fun x hx =>
              hsub (by rw [Finset.mem_coe, hmem_liftF]; exact ⟨x.2, hx⟩)
            have heq'' := hbi.2 Q'' hQ''_cl hsub''
            ext v
            rw [Finset.mem_coe, hmem_liftF]
            constructor
            · intro hvQ'
              have hvU : v ∈ U := fun hvs => hs_not (hvs ▸ hvQ')
              refine ⟨hvU, ?_⟩
              have : (⟨v, hvU⟩ : ↑U) ∈ Q'' := hvQ'
              rw [heq''] at this; exact this
            · rintro ⟨hvU, hvB⟩
              exact hsub (by rw [Finset.mem_coe, hmem_liftF]; exact ⟨hvU, hvB⟩)
        let Tnew : SimpleGraph (Option CT'.ι) := attachLeafGraph CT'.T i₀
        let newBag : Option CT'.ι → Finset V
          | none => Ns
          | some i => liftF (CT'.bag i)
        refine ⟨{
          ι := Option CT'.ι
          T := Tnew
          isTree := isTree_attach_leaf CT'.T CT'.isTree i₀
          bag := newBag
          bag_maxClique := fun a => by
            cases a with
            | none => exact hNs_max
            | some i => exact hall_max i
          bag_injective := fun a b hab => by
            cases a with
            | none =>
              cases b with
              | none => rfl
              | some j =>
                exfalso
                change Ns = liftF (CT'.bag j) at hab
                have hs_in : s ∈ liftF (CT'.bag j) := by rw [← hab]; simp [Ns]
                rw [hmem_liftF] at hs_in; exact hs_in.1 rfl
            | some i =>
              cases b with
              | none =>
                exfalso
                change liftF (CT'.bag i) = Ns at hab
                have hs_in : s ∈ liftF (CT'.bag i) := by rw [hab]; simp [Ns]
                rw [hmem_liftF] at hs_in; exact hs_in.1 rfl
              | some j =>
                congr 1
                apply CT'.bag_injective
                ext x
                have := congrArg (fun F => x.1 ∈ F) hab
                simpa [newBag, hmem_liftF, x.2] using this
          bag_surjective := fun Q hQ => by
            by_cases hsQ : s ∈ Q
            · refine ⟨none, ?_⟩
              have hsub : Q ⊆ (Ns : Set V) := by
                intro x hxQ
                by_cases hxs : x = s
                · subst hxs; simp [Ns]
                · simp [Ns, hQ.1 hsQ hxQ (Ne.symm hxs)]
              exact hQ.2 (Ns : Set V) hNs_max.1 hsub
            · let Q' : Set ↑U := {x | x.1 ∈ Q}
              have hQ'_max : IsMaxClique G' Q' := by
                refine ⟨fun x hx y hy hxy => hQ.1 hx hy (fun h => hxy (Subtype.ext h)), ?_⟩
                intro R hR hsub
                let Rv : Set V := Subtype.val '' R
                have hRv_cl : G.IsClique Rv := by
                  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
                  exact hR hx hy (fun h => hxy (congrArg Subtype.val h))
                have hQRv : Q ⊆ Rv := fun v hvQ =>
                  ⟨⟨v, fun hvs => hsQ (hvs ▸ hvQ)⟩, hsub hvQ, rfl⟩
                have heq := hQ.2 Rv hRv_cl hQRv
                ext x
                constructor
                · intro hxR
                  have : x.1 ∈ Rv := ⟨x, hxR, rfl⟩
                  rw [heq] at this; exact this
                · exact fun hx => hsub hx
              obtain ⟨i, hi⟩ := CT'.bag_surjective Q' hQ'_max
              refine ⟨some i, ?_⟩
              ext v
              simp only [newBag, Finset.mem_coe, hmem_liftF]
              constructor
              · rintro ⟨hvU, hvB⟩
                have : (⟨v, hvU⟩ : ↑U) ∈ Q' := by rw [← hi]; exact hvB
                exact this
              · intro hvQ
                have hvU : v ∈ U := fun hvs => hsQ (hvs ▸ hvQ)
                refine ⟨hvU, ?_⟩
                have : (⟨v, hvU⟩ : ↑U) ∈ Q' := hvQ
                rw [← hi] at this; exact this
          running_intersection := fun {a b} p hp k hk v hva hvb => by
            have path_some_avoids_none : ∀ {x y : CT'.ι} (q : Tnew.Walk (some x) (some y)),
                q.IsPath → none ∉ q.support := by
              intro x y q hq hmem
              have hq_nd := hq.support_nodup
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
              have hidx_pos : 0 < idx := by
                by_contra h0
                have h0' : idx = 0 := by omega
                subst h0'
                have hhead : q.support[0] = some x := by cases q <;> rfl
                rw [hhead] at hget; exact Option.some_ne_none _ hget
              have hidx_lt : idx + 1 < q.support.length := by
                by_contra hge
                have hlast : idx = q.support.length - 1 := by omega
                have hgl := q.getLast_support
                rw [List.getLast_eq_getElem] at hgl
                have hget_last : q.support[q.support.length - 1] = none := by
                  have := congrArg (fun t : Fin q.support.length => q.support.get t)
                    (Fin.ext hlast : (⟨idx, hidx⟩ : Fin q.support.length) = ⟨q.support.length - 1, by omega⟩)
                  simpa [hget] using this.symm
                rw [hgl] at hget_last
                exact Option.some_ne_none _ hget_last
              have hadj1 := walk_support_get_adj q (idx - 1) (by omega)
              have hadj2 := walk_support_get_adj q idx hidx_lt
              have hget' : q.support.get ⟨idx, hidx⟩ = none := hget
              have h1 : q.support.get ⟨idx - 1, by omega⟩ = some i₀ := by
                have hidx_eq : q.support.get ⟨idx - 1 + 1, by omega⟩ = none := by
                  rw [← hget']
                  exact congrArg q.support.get (Fin.ext (by dsimp; omega))
                have h1' : Tnew.Adj (q.support.get ⟨idx - 1, by omega⟩) none := hidx_eq ▸ hadj1
                cases h : q.support.get ⟨idx - 1, by omega⟩ with
                | none => rw [h] at h1'; exact False.elim h1'
                | some z => rw [h] at h1'; exact congrArg some h1'
              have h2 : q.support.get ⟨idx + 1, hidx_lt⟩ = some i₀ := by
                have h2' : Tnew.Adj none (q.support.get ⟨idx + 1, hidx_lt⟩) := hget' ▸ hadj2
                cases h : q.support.get ⟨idx + 1, hidx_lt⟩ with
                | none => rw [h] at h2'; exact False.elim h2'
                | some z => rw [h] at h2'; exact congrArg some h2'
              have hinj := (List.nodup_iff_injective_get.mp hq_nd) (h1.trans h2.symm)
              have hval : idx - 1 = idx + 1 := congrArg Fin.val hinj
              omega
            let emb : CT'.T →g Tnew := { toFun := some, map_rel' := fun h => h }
            have lift_down : ∀ {x y : CT'.ι} (q : Tnew.Walk (some x) (some y)),
                q.IsPath → ∃ q₀ : CT'.T.Walk x y, q₀.IsPath ∧
                  ∀ z, some z ∈ q.support → z ∈ q₀.support := by
              intro x y q hq
              have hno := path_some_avoids_none q hq
              have aux : ∀ {u₁ u₂ : Option CT'.ι} (r : Tnew.Walk u₁ u₂), none ∉ r.support →
                  ∀ (x' y' : CT'.ι) (hx : u₁ = some x') (hy : u₂ = some y'),
                    ∃ r₀ : CT'.T.Walk x' y', r = hx.symm ▸ hy.symm ▸ (r₀.map emb) := by
                intro u₁ u₂ r
                induction r with
                | nil =>
                  intro _ x' y' hx hy
                  have hxy : x' = y' := Option.some.inj (hx.symm.trans hy)
                  subst hxy; subst hx
                  exact ⟨.nil, rfl⟩
                | @cons a₁ a₂ a₃ ha₁₂ r' ih =>
                  intro hr x' y' hx hy
                  subst hx
                  cases a₂ with
                  | none => exact absurd (by simp) hr
                  | some z =>
                    obtain ⟨r₀, hr₀⟩ := ih (fun h => hr (by simp [h])) z y' rfl hy
                    subst hy
                    exact ⟨.cons ha₁₂ r₀, by rw [hr₀]; rfl⟩
              obtain ⟨q₀, hq₀⟩ := aux q hno x y rfl rfl
              refine ⟨q₀, ?_, ?_⟩
              · rw [hq₀] at hq
                rw [Walk.isPath_def]
                have hnd := hq.support_nodup
                rw [Walk.support_map] at hnd
                exact List.Nodup.of_map _ hnd
              · intro z hz
                rw [hq₀, Walk.support_map, List.mem_map] at hz
                obtain ⟨w, hw, hwz⟩ := hz
                exact (Option.some.inj hwz) ▸ hw
            cases a with
            | none =>
              cases b with
              | none =>
                cases p with
                | nil =>
                  simp only [Walk.support_nil, List.mem_singleton] at hk
                  rwa [hk]
                | cons _ q =>
                  exfalso
                  have hnd := hp.support_nodup
                  rw [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 (Walk.end_mem_support q)
              | some j =>
                rw [hmem_liftF] at hvb
                obtain ⟨hvU, hvj⟩ := hvb
                have hsv : G.Adj s v := by
                  simp only [newBag, Ns, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hva
                  exact hva.resolve_left hvU
                have hvi₀ : (⟨v, hvU⟩ : ↑U) ∈ CT'.bag i₀ := hK_sub_i₀ hsv
                cases p with
                | @cons _ c _ hnc p' =>
                  cases c with
                  | none => exact False.elim hnc
                  | some c₀ =>
                    have hc₀ : c₀ = i₀ := hnc
                    have hvc₀ : (⟨v, hvU⟩ : ↑U) ∈ CT'.bag c₀ := hc₀ ▸ hvi₀
                    simp only [Walk.support_cons, List.mem_cons] at hk
                    rcases hk with rfl | hk'
                    · exact hva
                    · have hp' : p'.IsPath := hp.of_cons
                      have hno := path_some_avoids_none p' hp'
                      cases k with
                      | none => exact absurd hk' hno
                      | some k₀ =>
                        obtain ⟨q₀, hq₀_p, hq₀_sup⟩ := lift_down p' hp'
                        rw [hmem_liftF]
                        exact ⟨hvU, CT'.running_intersection q₀ hq₀_p k₀ (hq₀_sup k₀ hk') ⟨v, hvU⟩ hvc₀ hvj⟩
            | some i =>
              cases b with
              | none =>
                have hrev := hp.reverse
                have hk_rev : k ∈ p.reverse.support := by simpa using hk
                cases hpr : p.reverse with
                | @cons _ c _ hnc p' =>
                  cases c with
                  | none => exact False.elim hnc
                  | some c₀ =>
                    have hc₀ : c₀ = i₀ := hnc
                    rw [hmem_liftF] at hva
                    obtain ⟨hvU, hvi⟩ := hva
                    have hsv : G.Adj s v := by
                      simp only [newBag, Ns, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                        true_and] at hvb
                      exact hvb.resolve_left hvU
                    have hvc₀ : (⟨v, hvU⟩ : ↑U) ∈ CT'.bag c₀ := hc₀ ▸ hK_sub_i₀ hsv
                    rw [hpr] at hrev hk_rev
                    simp only [Walk.support_cons, List.mem_cons] at hk_rev
                    rcases hk_rev with rfl | hk'
                    · exact hvb
                    · have hp' : p'.IsPath := hrev.of_cons
                      have hno := path_some_avoids_none p' hp'
                      cases k with
                      | none => exact absurd hk' hno
                      | some k₀ =>
                        obtain ⟨q₀, hq₀_p, hq₀_sup⟩ := lift_down p' hp'
                        rw [hmem_liftF]
                        exact ⟨hvU, CT'.running_intersection q₀ hq₀_p k₀ (hq₀_sup k₀ hk') ⟨v, hvU⟩ hvc₀ hvi⟩
              | some j =>
                have hno := path_some_avoids_none p hp
                cases k with
                | none => exact absurd hk hno
                | some k₀ =>
                  rw [hmem_liftF] at hva hvb ⊢
                  obtain ⟨hvU, hvi⟩ := hva
                  obtain ⟨_, hvj⟩ := hvb
                  obtain ⟨q₀, hq₀_p, hq₀_sup⟩ := lift_down p hp
                  exact ⟨hvU, CT'.running_intersection q₀ hq₀_p k₀ (hq₀_sup k₀ hk) ⟨v, hvU⟩ hvi hvj⟩
        }⟩

end ChordalToughness
