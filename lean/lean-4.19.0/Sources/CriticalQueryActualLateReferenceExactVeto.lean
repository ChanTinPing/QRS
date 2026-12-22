module

public import CriticalQueryActualLateReferenceGraphMarked
public import CriticalQueryReferenceActionVetoTV
public import CriticalQueryReferenceActionMean
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ref_macro_pair_in_supplement (R : Finset V) (W K : ℕ) (hW : R.card≤W+2)
    (hK : K≤R.card) (x : Finset V→Bool) (d : V)
    (j : ℕ) (hj : j<K) (u : Fin (W+3)×Fin R.card) (hu : u∈refMacroSlotSet R W x j) :
    refMacroSlotPair R W d x j u∈referenceActionSupplement R (fun _=>True) x K := by
  let g : RefFIFOState V→Prop := fun _=>True
  have hG := ref_macro_slot_geometry R W hW x d j (hj.trans_le hK) u hu
  apply referenceActionSupplement_mono R g x (show j+1≤K from hj)
  unfold referenceActionSupplement
  apply mem_union_right
  unfold referenceStencil
  exact mem_image.mpr ⟨((refMacroBirth R x j).getD u.1.val d,(refMacroDiscovered R x j).getD u.2.val d),
    mem_product.mpr ⟨mem_sdiff.mpr ⟨hG.2.2.2.2.1,hG.2.2.1⟩,List.mem_toFinset.mpr hG.2.2.2.1⟩,rfl⟩

omit [Fintype V] in
theorem reference_exact_graph_readout_from_augmented
    (R : Finset V) (W K : ℕ) (hW : R.card≤W+2) (hK : K≤R.card)
    (d : V) (x y : Finset V→Bool)
    (hT : referenceActionAugmentedTape R (fun _=>True) K y=referenceActionAugmentedTape R (fun _=>True) K x) :
    (refMacroCountPath R W K y,refMacroExactMarkPath R W K d y)=
      (refMacroCountPath R W K x,refMacroExactMarkPath R W K d x) := by
  let g : RefFIFOState V→Prop := fun _=>True
  have ht : referenceActionTape R g K y=referenceActionTape R g K x := congrArg Prod.fst hT
  have hS (j : ℕ) (hj : j≤K) : referenceActionState R g y j=referenceActionState R g x j :=
    referenceActionState_known R g j y x (reference_ordinary_action_tape_truncate R y x j K hj ht)
  have hC : refMacroCountPath R W K y=refMacroCountPath R W K x := by
    apply frozen_path_eq_of_pointwise
    intro i
    unfold refMacroCountPath
    rw [reference_graph_path_pointwise,reference_graph_path_pointwise,zero_add]
    exact reference_ordinary_count_observable_at_next_tape R y x W i.val (i.isLt.trans_le hK)
      (reference_ordinary_action_tape_truncate R y x (i.val+1) K i.isLt ht)
  refine Prod.ext hC ?_
  have hB (j : ℕ) (hj : j<K) : refMacroBirth R y j=refMacroBirth R x j := by
    unfold refMacroBirth
    rw [hS j hj.le,hS (j+1) hj]
  have hA (j : ℕ) (hj : j≤K) : refMacroDiscovered R y j=refMacroDiscovered R x j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change refMacroDiscovered R y j++refMacroBirth R y j=refMacroDiscovered R x j++refMacroBirth R x j
      rw [ih (j.le_succ.trans hj),hB j hj]
  have hBits := ((referenceActionAugmentedTape_fiber R g K x y).mp hT).2
  unfold refMacroExactMarkPath
  apply congrArg (pathEquiv (Finset (Fin (W+3)×Fin R.card)) K).symm
  funext i
  ext u
  have hSet : refMacroSlotSet R W y i.val=refMacroSlotSet R W x i.val := by
    have hx := matching_actual_reference_mask R W K x (refMacroCountPath R W K x) rfl i.val i.isLt
    have hy := matching_actual_reference_mask R W K y (refMacroCountPath R W K x) hC i.val i.isLt
    exact hy.trans hx.symm
  have hPair : refMacroSlotPair R W d y i.val u=refMacroSlotPair R W d x i.val u := by
    unfold refMacroSlotPair
    rw [hA i.val i.isLt.le,hB i.val i.isLt]
  rw [hSet]
  simp only [mem_filter,hPair]
  by_cases hu : u∈refMacroSlotSet R W x i.val
  · rw [hBits _ (ref_macro_pair_in_supplement R W K hW hK x d i.val i.isLt u hu)]
  · simp only [hu,false_and]

set_option maxHeartbeats 1000000 in
theorem reference_exact_graph_readout_veto_cost
    (R : Finset V) (W K : ℕ) (hW : R.card≤W+2) (hK : K≤R.card)
    (d : V) (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let T := fun x=>(refMacroCountPath R W K x,refMacroExactMarkPath R W K d x)
    let c := (1-q^3)^R.card.choose 3
    let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
    let D := q^3*((K:ℝ)*(1+R.card*q))*(R.card.choose 2:ℝ)
    E+D<c →
    EventTVBound (pushMass T (tiltedMass p (vetoWeight (erTriangleFree R)))) (pushMass T p.mass)
      (D/(c-E)+(E+D)/(c-(E+D))) := by
  classical
  dsimp only
  intro hh
  let g : RefFIFOState V→Prop := fun _=>True
  let Τ := referenceActionAugmentedTape R g K
  let T := fun x=>(refMacroCountPath R W K x,refMacroExactMarkPath R W K d x)
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let c := (1-q^3)^R.card.choose 3
  let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
  let D := q^3*((K:ℝ)*(1+R.card*q))*(R.card.choose 2:ℝ)
  let δ := q^3*mean p (fun x=>((referenceActionState R g x K).found.card:ℝ))*(R.card.choose 2:ℝ)
  let f (t : (ℕ×List (Finset V×Bool))×(Finset V→Option Bool)) :=
    if h : ∃ x,Τ x=t then T (Classical.choose h) else T (fun _=>false)
  have hEq : f∘Τ=T := by
    funext x
    have hx : ∃ y,Τ y=Τ x := ⟨x,rfl⟩
    simp only [Function.comp_apply,f,dite_eq_left hx]
    exact reference_exact_graph_readout_from_augmented R W K hW hK d x (Classical.choose hx)
      (Classical.choose_spec hx)
  have hD : δ≤D := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (referenceAction_mean_discovered_le R g q hq hq1 K) (pow_nonneg hq.le _))
    (Nat.cast_nonneg _)
  change E+D<c at hh
  have h0 : 0≤D := by unfold D; positivity
  have he : 0≤E := by unfold E; positivity
  have hSmall : E+δ<c := by linarith only [hh,hD]
  have H := referenceAction_veto_augmented_tv R g q hq hq1 K f hSmall
  change EventTVBound (pushMass (f∘Τ) _) (pushMass (f∘Τ) _) (δ/(c-E)+(E+δ)/(c-(E+δ))) at H
  rw [hEq] at H
  change EventTVBound (pushMass T _) (pushMass T p.mass) (D/(c-E)+(E+D)/(c-(E+D)))
  intro S
  apply (H S).trans
  apply add_le_add (div_le_div_of_nonneg_right hD (by linarith only [hh,h0]))
  exact (div_le_div_of_nonneg_right (by linarith only [hD]) (by linarith only [hSmall])).trans
    (div_le_div_of_nonneg_left (add_nonneg he h0) (by linarith only [hh]) (by linarith only [hD]))

#print axioms reference_exact_graph_readout_veto_cost
end
end JSP960.CriticalQuery.FixedSample

