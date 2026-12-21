module

public import CriticalQueryActualLateLayerEndpointPlan
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

theorem exact_chain_ancestor_in_closed_ball {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (s : ℕ) (j : Fin (m+1)) (hs : s≤j.val) :
    ordinalSAncestor F s (A.vertex j)∈ordinalClosedBall F s (A.vertex j) := by
  induction s generalizing j with
  | zero => simp [ordinalSAncestor,ordinalClosedBall]
  | succ s ih =>
    let i : Fin m := ⟨j.val-1,by omega⟩
    have he : j=i.succ := by
      apply Fin.ext
      change j.val=(j.val-1)+1
      omega
    have hSub : s ≤ i.castSucc.val := by change s≤j.val-1; omega
    have hParent : ordinalParentOrSelf F (A.vertex i.succ)=A.vertex i.castSucc := by
      rw [ordinalParentOrSelf,A.parent]; rfl
    have hm : A.vertex i.castSucc∈ordinalClosedParentStep F (A.vertex i.succ) :=
      (ordinal_mem_closed_step_iff _ _ _).mpr (Or.inr (Or.inr (A.parent i)))
    unfold ordinalSAncestor
    rw [he,Function.iterate_succ_apply,hParent]
    exact mem_biUnion.mpr ⟨A.vertex i.castSucc,hm,ih i.castSucc hSub⟩

theorem equal_ordinal_anchors_implies_near
    (F : AbstractOrdinalFIFO) (level : ℕ→ℕ) (hDepth : OrdinalDepthCorrect F level)
    (hOrd : ordinalInvariant F) (x y l r : ℕ) (hx : x<F.known) (hy : y<F.known)
    (hl : l≤level x) (hr : r≤level y)
    (hEq : ordinalSAncestor F l x=ordinalSAncestor F r y) :
    y∈ordinalClosedBall F (l+r) x := by
  obtain ⟨L,hL,hLD⟩:=ordinal_ancestral_chain_at_depth F level hDepth l x hx hl
  obtain ⟨R,hR,hRD⟩:=ordinal_ancestral_chain_at_depth F level hDepth r y hy hr
  have hA := exact_chain_ancestor_in_closed_ball L l (Fin.last l) (by simp)
  have hB := exact_chain_ancestor_in_closed_ball R r (Fin.last r) (by simp)
  rw [hL] at hA
  rw [hR] at hB
  rw [hEq] at hA
  exact ordinal_closed_ball_concat F hA (ordinal_closed_ball_symm F hOrd hy hB)

theorem literal_clean_cut_retained_far_pair_plan {W : ℕ} (cap : ℕ)
    (old new : List (IntegerAction W)) (hGood : ordinalCountListGood cap (new++old))
    (hOld : ordinalCountListGood cap old) (hNon : ∀ a∈new,a≠none)
    (hReady : (layerOrdinalFromCounts old).queue.next=[])
    (x y l r S radius : ℕ) (ω ε N : ℝ)
    (hx : x∈(ordinalFromCounts (new++old)).queue)
    (hy : y∈(ordinalFromCounts (new++old)).queue)
    (hl : frozenBirthOrdinalDepth (new++old) x=(layerOrdinalFromCounts old).queue.generation+l)
    (hr : frozenBirthOrdinalDepth (new++old) y=(layerOrdinalFromCounts old).queue.generation+r)
    (hFar : y∉ordinalClosedBall (ordinalFromCounts (new++old)) radius x)
    (hRadius : l+r≤radius)
    (hSum : l+r≤S) (hMix : ω^l*(2*N)≤ε ∧ ω^r*(2*N)≤ε) :
    ∃ P : RawEndpointPlan (ordinalFromCounts (new++old)) (ordinalFromCounts old).known S ω ε N,
      P.L.vertex (Fin.last P.l)=x ∧ P.R.vertex (Fin.last P.r)=y := by
  apply literal_clean_cut_raw_endpoint_plan cap old new hGood hOld hNon hReady x y l r S ω ε N
    hx hy hl hr _ hSum hMix
  intro hEq
  have hi := ordinal_from_counts_invariant (new++old)
  have hD := (frozen_birth_depth_correct cap (new++old) hGood).1
  have hh := equal_ordinal_anchors_implies_near _ _ hD hi x y l r
    (hi.1 x hx) (hi.1 y hy) (show l≤frozenBirthOrdinalDepth (new++old) x by omega)
      (show r≤frozenBirthOrdinalDepth (new++old) y by omega) hEq
  exact hFar (ordinal_closed_ball_mono _ hRadius _ hh)

theorem literal_far_pair_rejected_by_ball_count (F : AbstractOrdinalFIFO) (cap radius x : ℕ)
    (hCap : ordinalCapInvariant F cap) (U : Finset ℕ) :
    (U.filter (fun y=>y∈ordinalClosedBall F radius x)).card≤(cap+2)^radius := by
  apply le_trans _ (ordinal_closed_ball_card F cap hCap radius x)
  exact card_le_card (fun y hy=>(mem_filter.mp hy).2)

#print axioms literal_clean_cut_retained_far_pair_plan
end
end JSP960.CriticalQuery.FixedSample
