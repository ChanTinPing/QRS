module

public import BookPrivateCavitySameMColorSplit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def distinctWedge (u x y : V) : Prop := u≠x ∧ u≠y ∧ x≠y
instance (u x y : V) : Decidable (distinctWedge u x y) := by unfold distinctWedge; infer_instance

omit [Fintype V] [DecidableEq V] in
theorem distinctCycle_iff_wedge (u v x y : V) :
    distinctCycle u v x y ↔ distinctWedge u x y ∧ v≠u ∧ v≠x ∧ v≠y := by
  unfold distinctCycle distinctWedge
  tauto

theorem sum_const_avoid_three (u x y : V) (h : distinctWedge u x y) (f : ℝ) :
    (∑ v : V, if v≠u ∧ v≠x ∧ v≠y then f else 0)=((Fintype.card V : ℝ)-3)*f := by
  have hmem (v : V) : (v≠u ∧ v≠x ∧ v≠y) ↔ v ∉ ({u,x,y} : Finset V) := by simp
  simp_rw [hmem]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have he : (Finset.univ.filter (fun v => v ∉ ({u,x,y} : Finset V))) = ({u,x,y} : Finset V)ᶜ := by
    ext; simp
  rw [he,Finset.card_compl]
  obtain ⟨hux,huy,hxy⟩ := h
  have hc : ({u,x,y} : Finset V).card=3 := by simp [hux,huy,hxy]
  have hle : ({u,x,y} : Finset V).card≤Fintype.card V := Finset.card_le_univ _
  rw [Nat.cast_sub hle,hc]
  norm_num

theorem orderedColorSame_const (A : V → V → ℝ) :
    orderedColorSame A (fun _ _ _ _ => 1)=((Fintype.card V : ℝ)-3) *
      (∑ u,∑ x,∑ y, if distinctWedge u x y then A u x*A u y else 0) := by
  unfold orderedColorSame
  simp only [mul_one]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun v x =>
    ∑ y, if distinctCycle _ v x y then A _ x*A _ y else 0)]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun v y =>
    if distinctCycle _ v _ y then A _ _*A _ y else 0)]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  simp_rw [distinctCycle_iff_wedge]
  by_cases hw : distinctWedge u x y
  · simpa only [hw,true_and,ite_true] using sum_const_avoid_three u x y hw (A u x*A u y)
  · simp [hw]

theorem sum_const_avoid_four (u x y z : V) (h : distinctCycle u x y z) (f : ℝ) :
    (∑ v : V, if v≠u ∧ v≠x ∧ v≠y ∧ v≠z then f else 0)=((Fintype.card V : ℝ)-4)*f := by
  have hmem (v : V) : (v≠u ∧ v≠x ∧ v≠y ∧ v≠z) ↔ v ∉ ({u,x,y,z} : Finset V) := by simp
  simp_rw [hmem]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have he : (Finset.univ.filter (fun v => v ∉ ({u,x,y,z} : Finset V))) = ({u,x,y,z} : Finset V)ᶜ := by
    ext; simp
  rw [he,Finset.card_compl]
  obtain ⟨hux,huy,huz,hxy,hxz,hyz⟩ := h
  have hc : ({u,x,y,z} : Finset V).card=4 := by simp [hux,huy,huz,hxy,hxz,hyz]
  have hle : ({u,x,y,z} : Finset V).card≤Fintype.card V := Finset.card_le_univ _
  rw [Nat.cast_sub hle,hc]
  norm_num

omit [Fintype V] [DecidableEq V] in
theorem distinctCycle_insert_roots (u v x y z : V) :
    distinctCycle u v x y ∧ (z≠u ∧ z≠v ∧ z≠x ∧ z≠y) ↔
      distinctCycle u x y z ∧ v≠u ∧ v≠x ∧ v≠y ∧ v≠z := by
  unfold distinctCycle
  have h₁ : u≠v ↔ v≠u := ⟨Ne.symm,Ne.symm⟩
  have h₂ : z≠u ↔ u≠z := ⟨Ne.symm,Ne.symm⟩
  have h₃ : z≠v ↔ v≠z := ⟨Ne.symm,Ne.symm⟩
  have h₄ : z≠x ↔ x≠z := ⟨Ne.symm,Ne.symm⟩
  have h₅ : z≠y ↔ y≠z := ⟨Ne.symm,Ne.symm⟩
  rw [h₁,h₂,h₃,h₄,h₅]
  tauto

theorem orderedColorSame_exterior (A : V → V → ℝ) :
    orderedColorSame A (exteriorCodegree A)=((Fintype.card V : ℝ)-4) *
      (∑ u,∑ x,∑ y,∑ z, if distinctCycle u x y z then A u x*A u y*(A x z*A y z) else 0) := by
  unfold orderedColorSame exteriorCodegree
  have hf (u v x y : V) :
    (if distinctCycle u v x y then A u x*A u y *
      (∑ z, if z≠u ∧ z≠v ∧ z≠x ∧ z≠y then A x z*A y z else 0) else 0) =
    ∑ z, if distinctCycle u v x y ∧ (z≠u ∧ z≠v ∧ z≠x ∧ z≠y) then
      A u x*A u y*(A x z*A y z) else 0 := by
    rw [Finset.mul_sum]
    by_cases h : distinctCycle u v x y
    · simp only [h,true_and,ite_true]
      refine Finset.sum_congr rfl fun z _ => ?_
      split <;> simp_all
    · simp [h]
  have hg (u v x y z : V) :
      (if distinctCycle u v x y ∧ (z≠u ∧ z≠v ∧ z≠x ∧ z≠y) then
        A u x*A u y*(A x z*A y z) else 0) =
      (if distinctCycle u x y z ∧ v≠u ∧ v≠x ∧ v≠y ∧ v≠z then
        A u x*A u y*(A x z*A y z) else 0) := by
    by_cases h : distinctCycle u v x y ∧ (z≠u ∧ z≠v ∧ z≠x ∧ z≠y)
    · rw [ite_eq_left h,ite_eq_left ((distinctCycle_insert_roots ..).mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun hr => h ((distinctCycle_insert_roots ..).mpr hr))]
  let f (u v x y z : V) := if distinctCycle u x y z ∧ v≠u ∧ v≠x ∧ v≠y ∧ v≠z then
    A u x*A u y*(A x z*A y z) else 0
  calc
    _ = ∑ u, ∑ v, ∑ x, ∑ y, ∑ z, f u v x y z := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hf]
      exact Finset.sum_congr rfl (fun z _ => hg u v x y z)
    _ = ∑ u, ∑ x, ∑ y, ∑ z, ∑ v, f u v x y z := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      unfold f
      by_cases hw : distinctCycle u x y z
      · simpa only [hw,true_and,ite_true] using sum_const_avoid_four u x y z hw (A u x*A u y*(A x z*A y z))
      · simp [hw]

noncomputable def weightedWedge (A : V → V → ℝ) : ℝ :=
  (∑ u,∑ x,∑ y, if distinctWedge u x y then A u x*A u y else 0)/2

noncomputable def weightedDisjointPairs (A : V → V → ℝ) : ℝ :=
  (∑ u,∑ v,∑ x,∑ y, if distinctCycle u v x y then A u x*A v y else 0)/8

noncomputable def weightedPathFour (A : V → V → ℝ) : ℝ :=
  (∑ u,∑ v,∑ x,∑ y,∑ z, if distinctCycle u v x y ∧ (z≠u ∧ z≠v ∧ z≠x ∧ z≠y)
    then A u x*A v y*(A x z*A y z) else 0)/2

theorem orderedColorOpp_exterior (A : V → V → ℝ) :
    orderedColorOpp A (exteriorCodegree A)=2*weightedPathFour A := by
  unfold orderedColorOpp exteriorCodegree weightedPathFour
  have hf (u v x y : V) :
    (if distinctCycle u v x y then A u x*A v y *
      (∑ z, if z≠u ∧ z≠v ∧ z≠x ∧ z≠y then A x z*A y z else 0) else 0) =
    ∑ z, if distinctCycle u v x y ∧ (z≠u ∧ z≠v ∧ z≠x ∧ z≠y) then
      A u x*A v y*(A x z*A y z) else 0 := by
    rw [Finset.mul_sum]
    by_cases h : distinctCycle u v x y
    · simp only [h,true_and,ite_true]
      refine Finset.sum_congr rfl fun z _ => ?_
      split <;> simp_all
    · simp [h]
  simp_rw [hf]
  ring

omit [Fintype V] [DecidableEq V] in
theorem distinctCycle_swap_last (u x y z : V) :
    distinctCycle u x y z ↔ distinctCycle u x z y := by
  unfold distinctCycle
  have h : y≠z ↔ z≠y := ⟨Ne.symm,Ne.symm⟩
  rw [h]
  tauto

theorem orderedColorSame_exterior_eq_C4 (A : V → V → ℝ) (hS : ∀ u v,A u v=A v u) :
    orderedColorSame A (exteriorCodegree A)=8*((Fintype.card V : ℝ)-4)*signedC4 A := by
  rw [orderedColorSame_exterior]
  have h :
    (∑ u,∑ x,∑ y,∑ z, if distinctCycle u x y z then A u x*A u y*(A x z*A y z) else 0) =
      8*signedC4 A := by
    unfold signedC4
    rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ)≠0)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    have hp := distinctCycle_swap_last u x y z
    by_cases hz : distinctCycle u x z y
    · rw [ite_eq_left hz,ite_eq_left (hp.mpr hz)]
      unfold cycleWeight
      rw [hS z y,hS y u]
      ring
    · rw [ite_eq_right hz,ite_eq_right (fun hy => hz (hp.mp hy))]
  rw [h]
  ring

/-- Exact full-color four-cycle identity, with the root and tip pair sum taken as ordered
    and therefore normalized by four. No probabilistic input or triangle-free hypothesis. -/
theorem full_color_C4_identity (A : V → V → ℝ) (hS : ∀ u v,A u v=A v u) (k : ℝ) :
    orderedColorKernel A (fun u v x y => exteriorCodegree A u v x y-k)/4 =
      4*((Fintype.card V : ℝ)-4)*signedC4 A-weightedPathFour A
       -k*(((Fintype.card V : ℝ)-3)*weightedWedge A-4*weightedDisjointPairs A) := by
  rw [orderedColor_exterior_centered,orderedColorSame_exterior_eq_C4 A hS,
    orderedColorOpp_exterior,orderedColorSame_const]
  unfold weightedWedge weightedDisjointPairs orderedColorOpp
  simp only [mul_one]
  ring

end JSP960.BookPrivateCavity.SameM
