module

public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusSlice
public import CriticalQueryActualLateNativeMixtureTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section

theorem forest_apply_kernel_map_input {X Y A : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [DecidableEq A] (P : FiniteLaw X) (f : X→Y) (K : Y→FiniteLaw A) :
    applyFiniteRandomKernel (mapLaw P f) K=applyFiniteRandomKernel P (K∘f) := by
  apply finite_law_eq_of_path_means
  intro u
  unfold applyFiniteRandomKernel
  rw [pathMean_mapLaw,pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
  change pathMean (mapLaw P f) (fun y=>pathMean (K y) u)=_
  rw [pathMean_mapLaw]
  rfl

theorem forest_same_source_random_kernel_agree_except
    {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (P : FiniteLaw X) (K J : X→FiniteLaw A) (bad : X→Prop)
    (h : ∀ x,0<P.mass x→¬bad x→K x=J x) :
    halfMassL1 (applyFiniteRandomKernel P K) (applyFiniteRandomKernel P J)≤probability P bad := by
  classical
  unfold applyFiniteRandomKernel
  apply (halfMassL1_mapLaw_contraction _ _ _).trans
  apply (halfMassL1_join P P K J).trans
  have he : halfMassL1 P P=0 := by simp [halfMassL1]
  rw [he,zero_add,forest_probability_indicator_as_mean]
  unfold pathMean
  apply sum_le_sum
  intro x _
  by_cases hx : 0<P.mass x
  · apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
    change halfMassL1 (K x) (J x)≤(if bad x then (1:ℝ) else 0)
    by_cases hb : bad x
    · rw [ite_eq_left hb]
      exact native_halfMassL1_unit _ _
    · rw [ite_eq_right hb,h x hx hb]
      simp [halfMassL1]
  · have hz : P.mass x=0 := le_antisymm (le_of_not_gt hx) (P.nonneg x)
    simp [hz]

variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedPhysicalCanvasKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (K X : Finset V) (k n r : ℕ) (hk : k≤((univ:Finset V)\K).card) (d : V) :
    FiniteLaw (NativeQueryCanvas r) :=
  let T := forestPlantedCursor K k hk
  let S := K∪X
  let h := finalHistory n [] (forestPlantedEagerTape G T S n)
  let F := canonicalHistory G T h
  if hR : S.card=r then
    if hSize : F.state.processed.card≤r then
      mapLaw (uniformlyRelabelPairs
        (readEnumerationPairs (Subtype.val ∘ nativeSampleEquiv S d r hR)
          (literalInducedPairs G F.state.processed)))
        (fun E=>some (⟨F.state.processed.card,Nat.lt_succ_of_le hSize⟩,E))
    else nativeCanvasInvalid r
  else nativeCanvasInvalid r

set_option maxHeartbeats 2500000 in
theorem forest_planted_actual_canvas_comparison
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (K : Finset V) (k Δ B W n r : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hr : K.card+k=r) (d : V)
    (hΔ : ∀ x,(neighbors G x).card≤Δ) (hCap : Δ≤W+2)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (N : ℝ) (hN : 0<N) (hPop : N+(n:ℝ)*(Δ:ℝ)≤(((univ:Finset V)\K).card:ℝ)) :
    let T := forestPlantedCursor K k hk
    let U := (univ : Finset V)\K
    let Q := mapLaw (pathLaw
      (actualJointView (trueComponentKernel G T)
        (fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount W)) [] n) (mapPath Prod.fst n)
    let R := forestPlantedSeedOrdinalPairs K.toList d (literalInducedPairs G K)
    let ideal := fun w=>forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W n R K.card w)
    halfMassL1 (applyFiniteRandomKernel Q ideal)
      (applyFiniteRandomKernel (retainedSliceLaw U k hk)
        (fun X=>forestPlantedPhysicalCanvasKernel G K X k n r hk d))≤
      sliceMean U k (fun X=>if n<(forestPlantedReachSet G (K∪X) K).card then (1:ℝ) else 0)+
        (n:ℝ)*((n:ℝ)*(B:ℝ)*((k:ℝ)/N)) := by
  classical
  intro T U Q R ideal
  let P := retainedSliceLaw U k hk
  let z := fun X=>mapPath (forestPlantedArrivalCount W) n (forestPlantedEagerTape G T X n)
  let bad := fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G T hs)
  let E₁ := fun X=>n<(forestPlantedReachSet G (K∪X) K).card
  let E₂ := fun X=>(forestPlantedReachSet G (K∪X) K).card≤n ∧
    anyError bad n [] (forestPlantedEagerTape G T X n)
  have hTU : T.state.unseen=U := by simp [T,U,forestPlantedCursor,forestPlantedFIFOState]
  have hSL : retainedSliceLaw T.state.unseen T.quota T.valid=P := by
    have h : (⟨T.state.unseen,T.valid⟩ : {u : Finset V // k≤u.card})=⟨U,hk⟩ := Subtype.ext hTU
    exact congrArg (fun u : {u : Finset V // k≤u.card}=>retainedSliceLaw u.val k u.property) h
  have hQ : Q=mapLaw P z := by
    unfold Q
    rw [forest_planted_packet_actual_count_is_eager G T W n,hSL]
  rw [hQ,forest_apply_kernel_map_input P z ideal]
  have hc : halfMassL1 (applyFiniteRandomKernel P (ideal∘z))
      (applyFiniteRandomKernel P (fun X=>forestPlantedPhysicalCanvasKernel G K X k n r hk d))≤
        probability P (fun X=>E₁ X∨E₂ X) := by
    apply forest_same_source_random_kernel_agree_except
    intro X hx hE
    have hX : X∈U.powersetCard k := by
      by_contra h
      have he : P.mass X=0 := by unfold P retainedSliceLaw; exact ite_eq_right h
      exact hx.ne' he
    have hXu := (mem_powersetCard.mp hX).1
    have hXS : (K∪X)∩U=X := by
      ext v
      by_cases hv : v∈X
      · have hj := hXu hv
        simp [U,hv,(mem_sdiff.mp hj).2]
      · simp [U,hv]
    have hR : (K∪X).card=r := by
      have hd : Disjoint K X := disjoint_left.mpr (fun x hk hx=>(mem_sdiff.mp (hXu hx)).2 hk)
      rw [card_union_of_disjoint hd,(mem_powersetCard.mp hX).2,hr]
    have hFin : (forestPlantedReachSet G (K∪X) K).card≤n := le_of_not_gt (not_or.mp hE).1
    have hNo : ¬anyError bad n [] (forestPlantedEagerTape G T X n) :=
      fun h=> (not_or.mp hE).2 ⟨hFin,h⟩
    have hTape : forestPlantedEagerTape G T X n=forestPlantedEagerTape G T (K∪X) n :=
      forest_planted_eager_unseen G T X (K∪X) (by rw [hTU,hXS,inter_eq_left.mpr hXu]) n
    rw [hTape] at hNo
    let h := finalHistory n [] (forestPlantedEagerTape G T (K∪X) n)
    have hHist : ForestPlantedEagerHistory G T (K∪X) h :=
      forest_planted_eager_tape_history G T (K∪X) n [] .nil
    have hNoH : forestPlantedHistoryNoSurplus G T h :=
      forest_planted_no_surplus_history_of_tape G T n [] _ True.intro hNo
    have hLen : h.length=n := by
      have he : ∀ (j : ℕ) (a : List (Arrival (V:=V))) (w : Path (Arrival (V:=V)) j),
          (finalHistory j a w).length=a.length+j := by
        intro j
        induction j with
        | zero => simp [finalHistory]
        | succ j ih => intro a w; rw [finalHistory,ih,List.length_cons]; omega
      simpa only [h,List.length_nil,zero_add] using he n [] _
    have hQ' : k=((K∪X)∩((univ:Finset V)\K)).card := by
      rw [show ((K∪X)∩(univ\K))=X from hXS,(mem_powersetCard.mp hX).2]
    have hC := forest_planted_small_reach_finishes G K (K∪X) subset_union_left k hk hQ' hHist (hLen.symm ▸ hFin)
    have hClean := forest_planted_closed_no_extra_of_no_surplus G hTF K (K∪X) subset_union_left
      k hk hQ' hHist hNoH hC
    obtain ⟨hSize,hDec⟩ := forest_planted_eager_canvas_is_labelled_clean_core G K X k W n r hk hX hR d
      (fun x=>(hΔ x).trans hCap) hFin hClean
    change ideal (z X)=_
    unfold forestPlantedPhysicalCanvasKernel
    simp only [dite_eq_left hR,dite_eq_left hSize]
    exact hDec
  have hCheb : probability P E₂≤(n:ℝ)*((n:ℝ)*(B:ℝ)*((k:ℝ)/N)) := by
    rw [forest_probability_indicator_as_mean,pathMean_sliceLaw U k hk]
    have he := forest_planted_surplus_slice_on_small_reach G K k Δ B n n hk hΔ hB N hN hPop
    dsimp only at he
    apply le_trans _ he
    unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro X _
    let F₂ := (forestPlantedReachSet G (K∪X) K).card≤n ∧
      anyError (fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G
        (forestPlantedCursor K k hk) hs)) n []
          (forestPlantedEagerTape G (forestPlantedCursor K k hk) X n)
    by_cases hX : E₂ X
    · have hh : F₂ := hX
      dsimp only [F₂] at hh
      simp only [ite_eq_left hX,ite_eq_left hh,le_rfl]
    · have hh : ¬F₂ := hX
      dsimp only [F₂] at hh
      simp only [ite_eq_right hX,ite_eq_right hh,le_rfl]
  have hTail : probability P E₁≤sliceMean U k (fun X=>if E₁ X then (1:ℝ) else 0) := by
    rw [forest_probability_indicator_as_mean,pathMean_sliceLaw U k hk]
    apply le_of_eq
    congr 1
    funext X
    by_cases h : E₁ X <;> simp [h]
  exact hc.trans ((probability_union_le P E₁ E₂).trans (add_le_add hTail hCheb))

#print axioms forest_planted_actual_canvas_comparison
end
end JSP960.CriticalQuery.FixedSample
