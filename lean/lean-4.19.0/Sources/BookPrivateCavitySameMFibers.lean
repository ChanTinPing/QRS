module

public import BookPrivateCavitySameMOverlap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly
open scoped BigOperators

variable {X K : Type*} [Fintype X] [DecidableEq X] [DecidableEq K]

def fiber (key : X → K) (k : K) : Finset X := Finset.univ.filter (fun x => key x=k)

noncomputable def fiberMass (P : OutcomeLaw X) (key : X → K) (k : K) : ℝ :=
  ∑ x ∈ fiber key k, fullWeight P x

noncomputable def fiberTV (P Q : OutcomeLaw X) (key : X → K) (k : K) : ℝ :=
  (∑ x ∈ fiber key k,
    |fullWeight P x / fiberMass P key k - fullWeight Q x / fiberMass Q key k|) / 2

theorem weight_le_fiberMass (P : OutcomeLaw X) (key : X → K) (k : K)
    {x : X} (hx : x∈fiber key k) : fullWeight P x≤fiberMass P key k := by
  exact Finset.single_le_sum (fun y _ => fullWeight_nonneg P y) hx

theorem fiberMass_nonneg (P : OutcomeLaw X) (key : X → K) (k : K) :
    0≤fiberMass P key k := Finset.sum_nonneg fun x _ => fullWeight_nonneg P x

theorem rawTV_on_fiber_eq (P Q : OutcomeLaw X) (key : X → K) (k : K)
    (h : fiberMass P key k=fiberMass Q key k) :
    (∑ x ∈ fiber key k, |fullWeight P x-fullWeight Q x|)/2 =
      fiberMass P key k * fiberTV P Q key k := by
  by_cases he : fiberMass P key k=0
  · have hq : fiberMass Q key k=0 := h.symm.trans he
    rw [he,zero_mul]
    have ht : (∑ x ∈ fiber key k, |fullWeight P x-fullWeight Q x|)=0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hp := weight_le_fiberMass P key k hx
      have hq' := weight_le_fiberMass Q key k hx
      rw [he] at hp
      rw [hq] at hq'
      simp [le_antisymm hp (fullWeight_nonneg P x),le_antisymm hq' (fullWeight_nonneg Q x)]
    simp [ht]
  · unfold fiberTV
    rw [←h, ←mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [←sub_div,abs_div,abs_of_nonneg (fiberMass_nonneg P key k)]
    exact (mul_div_cancel₀ _ he).symm

variable [Fintype K]

theorem finiteTV_eq_sum_fiberTV (P Q : OutcomeLaw X) (key : X → K)
    (h : ∀ k, fiberMass P key k=fiberMass Q key k) :
    finiteTV P Q = ∑ k, fiberMass P key k * fiberTV P Q key k := by
  unfold finiteTV
  simp_rw [←rawTV_on_fiber_eq P Q key _ (h _)]
  rw [←Finset.sum_div]
  congr 1
  exact (Finset.sum_fiberwise (s:=Finset.univ) (g:=key) (f:=fun x => |fullWeight P x-fullWeight Q x|)).symm

end JSP960.BookPrivateCavity.SameM
