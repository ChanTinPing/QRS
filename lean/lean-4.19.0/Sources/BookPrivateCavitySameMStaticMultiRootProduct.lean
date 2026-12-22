module

public import BookPrivateCavitySameMStaticMultiRootFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {I V : Type*} [Fintype I] [Fintype V]

noncomputable def pairColourIndicator (A : V→V→Bool) (r₀ r : Bool→V→Bool) (p : ℕ) : ℝ := by
  classical exact if colourPairAllowed A r₀ r p then 1 else 0

noncomputable def jointColourIndicator (A : V→V→Bool) (r₀ r : I→Bool→V→Bool) (p : ℕ) : ℝ := by
  classical
  exact if (∀ i x,extIncident r i x=extIncident r₀ i x) ∧
    (∀ i b,graphVertexDeg (multiRootGraph A r) (Sum.inl (i,b))%2=p) ∧
    triangleFreeBool (multiRootGraph A r) ∧ multiRootSpokeCount r=multiRootSpokeCount r₀ then 1 else 0

theorem jointColourIndicator_product (A : V→V→Bool) (r₀ r : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) :
    jointColourIndicator A r₀ r p=∏ i,pairColourIndicator A (r₀ i) (r i) p := by
  classical
  unfold jointColourIndicator pairColourIndicator
  simp only [multiRoot_colour_fibre_factor A r₀ r p hA]
  split
  next h => simp [h]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable [DecidableEq I] [DecidableEq V]

/-- The conditional uniform colour law on an empty block of root pairs factors exactly,
not merely up to a covariance error. The joint normalizer is included. -/
theorem jointColour_product_moments (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (w : I→(Bool→V→Bool)→ℝ) :
    (∑ r : I→Bool→V→Bool,jointColourIndicator A r₀ r p*(∏ i,w i (r i)))=
      ∏ i,∑ q : Bool→V→Bool,pairColourIndicator A (r₀ i) q p*w i q := by
  classical
  simp_rw [jointColourIndicator_product A r₀ _ p hA,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (q : Bool→V→Bool)=>pairColourIndicator A (r₀ i) q p*w i q)).symm

theorem jointColour_normalized_moments (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (w : I→(Bool→V→Bool)→ℝ) :
    (∑ r : I→Bool→V→Bool,jointColourIndicator A r₀ r p*(∏ i,w i (r i)))/
      (∑ r : I→Bool→V→Bool,jointColourIndicator A r₀ r p)=
      ∏ i, (∑ q : Bool→V→Bool,pairColourIndicator A (r₀ i) q p*w i q)/
        (∑ q : Bool→V→Bool,pairColourIndicator A (r₀ i) q p) := by
  have hZ := jointColour_product_moments A r₀ p hA (fun _ _=>1)
  simp only [Finset.prod_const_one,mul_one] at hZ
  rw [jointColour_product_moments A r₀ p hA w,hZ,Finset.prod_div_distrib]

end JSP960.BookPrivateCavity.SameM
