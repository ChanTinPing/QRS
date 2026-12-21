module

public import CriticalQueryActualLateLayerPrivateChain
public import CriticalQueryActualOrdinalBalls
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

def ordinalParentOrSelf (F : AbstractOrdinalFIFO) (x : ℕ) : ℕ := (F.parent x).getD x

def ordinalSAncestor (F : AbstractOrdinalFIFO) (s x : ℕ) : ℕ :=
  (ordinalParentOrSelf F)^[s] x

theorem exact_ordinal_chain_ancestor {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) (s : ℕ) (j : Fin (m+1)) (hs : s≤j.val) :
    ordinalSAncestor F s (A.vertex j)=A.vertex ⟨j.val-s,by omega⟩ := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
    let i : Fin m := ⟨j.val-1,by omega⟩
    have he : j=i.succ := by
      apply Fin.ext
      change j.val=(j.val-1)+1
      omega
    have hSub : s ≤ i.castSucc.val := by change s≤j.val-1; omega
    have hParent : ordinalParentOrSelf F (A.vertex i.succ)=A.vertex i.castSucc := by
      rw [ordinalParentOrSelf,A.parent]; rfl
    have hP' : ordinalParentOrSelf F (A.vertex j)=A.vertex i.castSucc := by rw [he,hParent]
    unfold ordinalSAncestor
    rw [Function.iterate_succ_apply,hP']
    have H := ih i.castSucc hSub
    unfold ordinalSAncestor at H
    rw [H]
    apply congrArg A.vertex
    apply Fin.ext
    change j.val-1-s=j.val-(s+1)
    omega

theorem exact_ordinal_chain_anchor {F : AbstractOrdinalFIFO} {m : ℕ}
    (A : OrdinalAncestryChain F m) :
    ordinalSAncestor F m (A.vertex (Fin.last m))=A.vertex 0 := by
  have hA := exact_ordinal_chain_ancestor A m (Fin.last m) (by simp)
  simpa only [Fin.val_last,Nat.sub_self,Fin.mk_zero] using hA

theorem literal_clean_cut_raw_endpoint_plan {W : ℕ} (cap : ℕ)
    (old new : List (IntegerAction W)) (hGood : ordinalCountListGood cap (new++old))
    (hOld : ordinalCountListGood cap old) (hNon : ∀ a∈new,a≠none)
    (hReady : (layerOrdinalFromCounts old).queue.next=[])
    (x y l r S : ℕ) (ω ε N : ℝ)
    (hx : x∈(ordinalFromCounts (new++old)).queue)
    (hy : y∈(ordinalFromCounts (new++old)).queue)
    (hl : frozenBirthOrdinalDepth (new++old) x=(layerOrdinalFromCounts old).queue.generation+l)
    (hr : frozenBirthOrdinalDepth (new++old) y=(layerOrdinalFromCounts old).queue.generation+r)
    (hSep : ordinalSAncestor (ordinalFromCounts (new++old)) l x≠
      ordinalSAncestor (ordinalFromCounts (new++old)) r y)
    (hSum : l+r≤S) (hMix : ω^l*(2*N)≤ε ∧ ω^r*(2*N)≤ε) :
    ∃ P : RawEndpointPlan (ordinalFromCounts (new++old)) (ordinalFromCounts old).known S ω ε N,
      P.L.vertex (Fin.last P.l)=x ∧ P.R.vertex (Fin.last P.r)=y := by
  let F := ordinalFromCounts (new++old)
  let k := (ordinalFromCounts old).known
  let g := (layerOrdinalFromCounts old).queue.generation
  let f := frozenBirthOrdinalDepth (new++old)
  obtain ⟨L,hL,hL0,hLN,hLD⟩:=literal_clean_cut_private_chain cap old new hGood hOld hNon hReady x l hx hl
  obtain ⟨R,hR,hR0,hRN,hRD⟩:=literal_clean_cut_private_chain cap old new hGood hOld hNon hReady y r hy hr
  have hXL := exact_ordinal_chain_anchor L
  have hYR := exact_ordinal_chain_anchor R
  rw [hL] at hXL
  rw [hR] at hYR
  have hSep' : L.vertex 0≠R.vertex 0 := by simpa only [hXL,hYR] using hSep
  have hDisj := ordinal_two_chains_disjoint_from_distinct_equal_layer_starts F f g l r L R
    (fun i=>(hLD i).2) (fun i=>(hRD i).2) hSep'
  have hLZ : ordinalChainProgress L k=0 := card_eq_zero.mpr (by
    ext i
    simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
    exact not_lt_of_ge (hLN i))
  have hRZ : ordinalChainProgress R k=0 := card_eq_zero.mpr (by
    ext i
    simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
    exact not_lt_of_ge (hRN i))
  change ordinalChainProgress L (ordinalFromCounts old).known=0 at hLZ
  change ordinalChainProgress R (ordinalFromCounts old).known=0 at hRZ
  refine ⟨⟨l,r,L,R,hDisj,hL0,hR0,(hLD _).1,(hRD _).1,?_,?_⟩,hL,hR⟩
  · simpa only [hLZ,hRZ,Nat.sub_zero] using hSum
  · simpa only [hLZ,hRZ,Nat.sub_zero] using hMix

#print axioms literal_clean_cut_raw_endpoint_plan
end
end JSP960.CriticalQuery.FixedSample
