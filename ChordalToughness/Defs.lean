import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Definitions for Minimally Tough Chordal Graphs

This file defines chordal graphs, toughness, minimal $t$-toughness (matching the exact
definitions in `FormalConjectures/Mathoverflow/210811.lean` and
`FormalConjectures/Arxiv/2603.05100/MinimallyToughChordal.lean`), simplicial vertices,
and clique trees.
-/

namespace ChordalToughness

open SimpleGraph

variable {V : Type*}

/-- A graph is *chordal* if it contains no induced cycle of length `k ≥ 4`.
Matches `SimpleGraph.IsChordal` in `FormalConjectures`. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G

/-- The number of connected components of the graph `G - S` obtained from `G` by deleting
the vertices in `S`. Matches `Mathoverflow210811.numComponents`. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- A graph `G` is `t`-tough if deleting any set `S` of vertices that disconnects `G`
leaves at most `|S| / t` components, i.e., `t * c(G - S) ≤ |S|` whenever `c(G - S) > 1`.
Matches `Mathoverflow210811.IsTough`. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The toughness of `G` is `t`: `G` is `t`-tough, and not `t'`-tough for any `t' > t`.
Matches `Mathoverflow210811.HasToughness`. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- A graph `G` is minimally `t`-tough if its toughness is `t` and deleting any edge
destroys `t`-toughness. Matches `Mathoverflow210811.IsMinimallyTough`. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

/-- A vertex `s` is *simplicial* in `G` if its open neighborhood `G.neighborSet s` is a clique. -/
def IsSimplicial (G : SimpleGraph V) (s : V) : Prop :=
  G.IsClique (G.neighborSet s)

/-- A maximal clique of `G` (as a `Set V`). -/
def IsMaxClique (G : SimpleGraph V) (Q : Set V) : Prop :=
  G.IsClique Q ∧ ∀ Q', G.IsClique Q' → Q ⊆ Q' → Q' = Q

/-- A *clique tree* of a finite graph `G` consists of a finite tree `T` on an index type `ι`
and a map `bag : ι → Finset V` assigning each node a maximal clique of `G`, bijecting onto
the maximal cliques of `G`, and satisfying the running intersection property:
if a vertex `v` belongs to `bag i` and `bag j`, then `v` belongs to `bag k` for every node `k`
on the unique path between `i` and `j` in `T`. -/
structure CliqueTree (G : SimpleGraph V) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  T : SimpleGraph ι
  isTree : T.IsTree
  bag : ι → Finset V
  bag_maxClique : ∀ i, IsMaxClique G (bag i : Set V)
  bag_injective : Function.Injective bag
  bag_surjective : ∀ Q : Set V, IsMaxClique G Q → ∃ i, (bag i : Set V) = Q
  running_intersection : ∀ {i j : ι} (p : T.Walk i j), p.IsPath →
    ∀ k ∈ p.support, ∀ v : V, v ∈ bag i → v ∈ bag j → v ∈ bag k

attribute [instance] CliqueTree.fintype CliqueTree.decEq

/-- A node `i` of a clique tree `CT` is a *leaf* with unique neighbor `j` if `T.Adj i j` and
every neighbor of `i` equals `j`. -/
def CliqueTree.IsLeafWith {G : SimpleGraph V} (CT : CliqueTree G) (i j : CT.ι) : Prop :=
  CT.T.Adj i j ∧ ∀ k, CT.T.Adj i k → k = j

/-- A node `i` is a *leaf* of `CT` if it has a unique neighbor. -/
def CliqueTree.IsLeaf {G : SimpleGraph V} (CT : CliqueTree G) (i : CT.ι) : Prop :=
  ∃ j, CT.IsLeafWith i j

/-- A clique tree has diameter at most `d` if every simple path in `CT.T` has length at most `d`. -/
def CliqueTree.DiamLe {G : SimpleGraph V} (CT : CliqueTree G) (d : ℕ) : Prop :=
  ∀ {i j : CT.ι} (p : CT.T.Walk i j), p.IsPath → p.length ≤ d

/-- A graph has diameter at most `2` if any two distinct non-adjacent vertices share a common
neighbor. -/
def DiamLeTwo (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w

end ChordalToughness
