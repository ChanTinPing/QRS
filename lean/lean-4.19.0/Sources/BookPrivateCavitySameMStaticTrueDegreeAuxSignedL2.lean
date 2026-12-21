module

public import BookPrivateCavitySameMStaticTrueDegreeAuxPhysicalL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

/-- Signed coefficients are allowed. The bound uses the total absolute
nominal mass, not the square root of the number of gate patterns. -/
theorem aux_signed_weighted_sq {ι : Type*} (A : Finset ι) (a f ν : ι→ℝ)
    (hν : ∀ i∈A,0<ν i) :
    (∑ i∈A,a i*f i)^2 ≤ (∑ i∈A,|a i| *ν i)*(∑ i∈A,(|a i| /ν i)*(f i)^2) := by
  let u i := Real.sqrt (|a i| *ν i)
  let v i := a i*f i/u i
  have hUV (i : ι) (hi : i∈A) : u i*v i=a i*f i := by
    by_cases ha : a i=0
    · simp [ha,v]
    · have hp := Real.sqrt_pos_of_pos (mul_pos (abs_pos.mpr ha) (hν i hi))
      dsimp [v]
      rw [←mul_div_assoc]
      exact mul_div_cancel_left₀ _ hp.ne'
  have hU (i : ι) (hi : i∈A) : (u i)^2=|a i| *ν i :=
    Real.sq_sqrt (mul_nonneg (abs_nonneg _) (hν i hi).le)
  have hV (i : ι) (hi : i∈A) : (v i)^2=(|a i| /ν i)*(f i)^2 := by
    by_cases ha : a i=0
    · simp [ha,v]
    · dsimp [v]
      rw [div_pow,hU i hi,mul_pow,←sq_abs]
      have hApos := abs_pos.mpr ha
      field_simp [(hν i hi).ne',hApos.ne']
      rw [←sq_abs (a i)]
      ring
  have hC := sum_mul_sq_le_sq_mul_sq A u v
  have h0 : (∑ i∈A,u i*v i)=(∑ i∈A,a i*f i) := sum_congr rfl hUV
  have h1 : (∑ i∈A,(u i)^2)=(∑ i∈A,|a i| *ν i) := sum_congr rfl hU
  have h2 : (∑ i∈A,(v i)^2)=(∑ i∈A,(|a i| /ν i)*(f i)^2) := sum_congr rfl hV
  simpa only [h0,h1,h2] using hC

theorem degree_aux_signed_nominal_mass_L2 {ι : Type*} (A : Finset ι)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (k i : ℕ) (G : Graph)
    (a ν : ι→ℝ) (f : ι→Graph→ℝ) (ε : ℝ) (hν : ∀ j∈A,0<ν j)
    (hF : ∀ j∈A,guardedHostMean T good (fun G=>(f j G-ν j)^2) k i G≤ε*(ν j)^2) :
    guardedHostMean T good (fun G=>((∑ j∈A,a j*f j G)-(∑ j∈A,a j*ν j))^2) k i G≤
      ε*(∑ j∈A,|a j| *ν j)^2 := by
  let S := ∑ j∈A,|a j| *ν j
  have hS : 0≤S := sum_nonneg (fun j hj=>mul_nonneg (abs_nonneg _) (hν j hj).le)
  have hStep (G : Graph) : ((∑ j∈A,a j*f j G)-(∑ j∈A,a j*ν j))^2≤
      S*∑ j∈A,(|a j| /ν j)*(f j G-ν j)^2 := by
    simp only [←sum_sub_distrib,←mul_sub]
    exact aux_signed_weighted_sq A a (fun j=>f j G-ν j) ν hν
  have hM := guardedHostMean_mono T good _ _ hStep k i G
  rw [guardedHostMean_mul,guardedHostMean_finite_sum] at hM
  have hL : (∑ j∈A,guardedHostMean T good (fun G=>(|a j| /ν j)*(f j G-ν j)^2) k i G)≤ε*S := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [guardedHostMean_mul]
    have hh := mul_le_mul_of_nonneg_left (hF j hj) (div_nonneg (abs_nonneg (a j)) (hν j hj).le)
    convert hh using 1
    field_simp [(hν j hj).ne']
    ring
  exact hM.trans ((mul_le_mul_of_nonneg_left hL hS).trans_eq (by ring))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
