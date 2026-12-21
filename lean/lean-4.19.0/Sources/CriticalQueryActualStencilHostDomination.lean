module

public import CriticalQueryActualStencilSupportedPath
@[expose] public section

/-! The reduced-stencil constants come from the actual numerical replay
ledger. Every intermediate sibling offer is pointwise dominated by 2P,
and a forced root has pointwise mass at most 2/n. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem literal_stencil_child_available_ratio
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length≤Wh.K) (x : V) (xs : List V)
    (hQ : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (B : Finset V) (j : ℕ) (hj : j≤Wh.cap)
    (hF : B⊆hostHits G x (orderedFineCursor G T W h).state.unseen)
    (hB : (hostHits G x (orderedFineCursor G T W h).state.unseen).card≤B.card+j)
    (hHalf : 2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card) :
    B⊆neighbors G x ∧ (neighbors G x).card≤2*B.card := by
  let C := orderedFineCursor G T W h
  have hA : x∈oldActive C.state := by
    change C.state.queue.current=x::xs at hQ
    simp [oldActive,active,hQ]
  have hX : x∉C.state.processed := fun he=>disjoint_left.mp hL.live.2.2.2.1 hA he
  have hLost := deterministic_full_host_fresh_debt G C.state.processed C.state.roots x hX Wh.B Wh.codegrees
  rw [←hL.unseen] at hLost
  have hMul : C.state.processed.card*Wh.B≤Wh.K*Wh.B := Nat.mul_le_mul_right Wh.B (hL.proc.trans hLen)
  have hR : C.state.roots.card≤Wh.K := hL.roots.trans hLen
  change (hostHits G x C.state.unseen).card≤B.card+j at hB
  change (neighbors G x).card≤(hostHits G x C.state.unseen).card+C.state.processed.card*Wh.B+
    C.state.roots.card at hLost
  refine ⟨hF.trans (filter_subset_filter _ (subset_univ _)),?_⟩
  omega

theorem literal_stencil_neighbor_factor_at_feasible_row
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length≤Wh.K) (x : V) (xs : List V)
    (hQ : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (B : Finset V) (hB0 : B.Nonempty) (j : ℕ) (hj : j≤Wh.cap)
    (hF : B⊆hostHits G x (orderedFineCursor G T W h).state.unseen)
    (hB : (hostHits G x (orderedFineCursor G T W h).state.unseen).card≤B.card+j)
    (hHalf : 2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card)
    (z : V) (κ : ℝ) (hκ : 0<κ) (s : ℕ) :
    pathMean (uniformRootLaw B hB0) (fun y=>connectorStateValue
      (ordinaryNeighborLaw G Wh.nonemptyRow) z 2 κ (.active s y))≤
      connectorStateValue (ordinaryNeighborLaw G Wh.nonemptyRow) z 2 κ (.active (s+1) x) := by
  obtain ⟨hS,hRatio⟩:=literal_stencil_child_available_ratio G Wh T W d h hL hLen x xs hQ B j hj hF hB hHalf
  exact physical_literal_one_neighbor_factor G Wh.nonemptyRow x z B hB0 hS 2 κ (by norm_num)
    hκ (by exact_mod_cast hRatio) s

theorem literal_stencil_root_atom_at_feasible_row
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length≤Wh.K) (hHalf : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hU : (orderedFineCursor G T W h).state.unseen.Nonempty) (x : V) :
    (uniformRootLaw (orderedFineCursor G T W h).state.unseen hU).mass x≤2/(Fintype.card V:ℝ) := by
  let C := orderedFineCursor G T W h
  have H := unseen_card_cap G (univ : Finset V) C.state.processed C.state.roots Wh.Δ
    (fun u _=>Wh.degrees u)
  rw [←hL.unseen,card_univ] at H
  have hMul : C.state.processed.card*Wh.Δ≤Wh.K*Wh.Δ := Nat.mul_le_mul_right Wh.Δ (hL.proc.trans hLen)
  have hR : C.state.roots.card≤Wh.K := hL.roots.trans hLen
  change Fintype.card V≤C.state.unseen.card+(C.state.processed.card*Wh.Δ+C.state.roots.card) at H
  have hp : Fintype.card V≤2*C.state.unseen.card := by omega
  exact physical_lift_root_atom_bound _ hU (by exact_mod_cast hp) x

#print axioms literal_stencil_neighbor_factor_at_feasible_row
#print axioms literal_stencil_root_atom_at_feasible_row
end
end JSP960.CriticalQuery.FixedSample
