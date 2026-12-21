module

public import BookPrivateCavitySameMStaticMultiRootMoments
public import BookPrivateCavitySameMStaticFiniteMoments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

theorem jointColour_variance_sum (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (h0 : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (f : I→(Bool→V→Bool)→ℝ) (hMean : ∀ i,pairColourE A (r₀ i) p (f i)=0) :
    jointColourE A r₀ p (fun r=>(∑ i,f i (r i))^2)=
      ∑ i,pairColourE A (r₀ i) p (fun x=>(f i x)^2) := by
  let mass := fun r : I→Bool→V→Bool=>jointColourIndicator A r₀ r p/
    (∑ q : I→Bool→V→Bool,jointColourIndicator A r₀ q p)
  have hm (g : (I→Bool→V→Bool)→ℝ) :
      jointColourE A r₀ p g=finiteWeightedMean mass g := by
    unfold jointColourE finiteWeightedMean mass
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun r _=>by ring)
  rw [hm,finiteWeightedMean_count_sq mass Finset.univ (fun i r=>f i (r i))]
  simp_rw [←hm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simpa only [←pow_two] using jointColour_one_moment A r₀ p hA h0 i (fun x=>(f i x)^2)
  · intro j _ hj
    rw [jointColour_two_moments A r₀ p hA h0 i j hj.symm,hMean,zero_mul]
  · simp

theorem jointColour_variance_mean_le (A : V→V→Bool) (r₀ : I→Bool→V→Bool) (p : ℕ)
    (hA : triangleFreeBool A) (h0 : ∀ i,colourPairAllowed A (r₀ i) (r₀ i) p)
    (f : I→(Bool→V→Bool)→ℝ) (hMean : ∀ i,pairColourE A (r₀ i) p (f i)=0)
    (B : ℝ) (hN : 0<(Fintype.card I:ℝ))
    (hB : ∀ i,pairColourE A (r₀ i) p (fun x=>(f i x)^2)≤B) :
    jointColourE A r₀ p (fun r=>((∑ i,f i (r i))/(Fintype.card I:ℝ))^2)≤B/Fintype.card I := by
  let n := (Fintype.card I:ℝ)
  have h_scale : jointColourE A r₀ p (fun r=>((∑ i,f i (r i))/n)^2)=
      jointColourE A r₀ p (fun r=>(∑ i,f i (r i))^2)/n^2 := by
    unfold jointColourE
    simp_rw [div_pow,←mul_div_assoc]
    rw [←Finset.sum_div]
    ring
  rw [h_scale,jointColour_variance_sum A r₀ p hA h0 f hMean]
  apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
  calc
    _ ≤ ∑ _ : I,B := Finset.sum_le_sum fun i _=>hB i
    _ = _ := by simp [n]; field_simp [hN.ne']; ring

end JSP960.BookPrivateCavity.SameM
