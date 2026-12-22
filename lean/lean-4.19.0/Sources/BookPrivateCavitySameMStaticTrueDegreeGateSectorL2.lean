module

public import BookPrivateCavitySameMStaticTrueDegreeAuxSignedL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_guarded_mean_add (T : Finset Offer) (good : ℕ→Graph→Prop)
    (f g : Graph→ℝ) (k i : ℕ) (G : Graph) :
    guardedHostMean T good (fun G=>f G+g G) k i G =
      guardedHostMean T good f k i G+guardedHostMean T good g k i G := by
  induction k generalizing i G with
  | zero => by_cases h : good i G <;> simp [guardedHostMean,h]
  | succ k ih =>
    by_cases h : good i G
    · simp only [guardedHostMean,ite_eq_left h,ih,sum_add_distrib,add_div]
    · simp [guardedHostMean,h]

theorem degree_gate_guarded_mean_one_le (T : Finset Offer) (good : ℕ→Graph→Prop)
    (k i : ℕ) (G : Graph) : guardedHostMean T good (fun _=>1) k i G≤1 := by
  induction k generalizing i G with
  | zero => by_cases h : good i G <;> simp [guardedHostMean,h]
  | succ k ih =>
    by_cases h : good i G
    · simp only [guardedHostMean,ite_eq_left h]
      refine (div_le_div_of_nonneg_right (sum_le_sum (fun u _=>ih _ _))
        (Nat.cast_nonneg _)).trans ?_
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact div_self_le_one _
    · simp [guardedHostMean,h]

theorem degree_gate_guarded_mean_final_mono (T : Finset Offer) (good : ℕ→Graph→Prop)
    (f g : Graph→ℝ) (k i : ℕ) (G : Graph) (h : ∀ H,good (i+k) H→f H≤g H) :
    guardedHostMean T good f k i G≤guardedHostMean T good g k i G := by
  induction k generalizing i G with
  | zero =>
    by_cases hw : good i G
    · simpa [guardedHostMean,hw] using h G (by simpa using hw)
    · simp [guardedHostMean,hw]
  | succ k ih =>
    by_cases hw : good i G
    · simp only [guardedHostMean,ite_eq_left hw]
      exact div_le_div_of_nonneg_right (sum_le_sum (fun u _=>ih (i+1) (removeOffer G u)
        (fun H hg=>h H (by convert hg using 1; omega)))) (Nat.cast_nonneg _)
    · simp [guardedHostMean,hw]

/-- Converts signed template count control and a relative weight error into
the actual good-prefix quadratic error. No union bound on bad graph states
and no factor proportional to the number of template types. -/
theorem degree_gate_sector_L2 {ι : Type*} (A : Finset ι) (T : Finset Offer)
    (good : ℕ→Graph→Prop) (k i : ℕ) (G : Graph)
    (w ν : ι→ℝ) (f : ι→Graph→ℝ) (K R : Graph→ℝ) (ε δ η : ℝ)
    (hν : ∀ j∈A,0<ν j)
    (hF : ∀ j∈A,guardedHostMean T good (fun H=>(f j H-ν j)^2) k i G≤ε*(ν j)^2) :
    let s := ∑ j∈A,|w j| * ν j
    (∀ H,good (i+k) H→
      |K H-∑ j∈A,w j*f j H|≤δ*(∑ j∈A,|w j| * f j H)+R H) →
    guardedHostMean T good (fun H=>(R H)^2) k i G≤η*s^2 →
    guardedHostMean T good (fun H=>(K H-∑ j∈A,w j*ν j)^2) k i G≤
      (3*ε+6*δ^2*(ε+1)+3*η)*s^2 := by
  intro s hK hR
  let P (H : Graph) := ∑ j∈A,w j*f j H
  let Q (H : Graph) := ∑ j∈A,|w j| * f j H
  let μ := ∑ j∈A,w j*ν j
  let U (H : Graph) := (P H-μ)^2
  let V (H : Graph) := (Q H-s)^2
  have hU : guardedHostMean T good U k i G≤ε*s^2 :=
    degree_aux_signed_nominal_mass_L2 A T good k i G w ν f ε hν hF
  have hV : guardedHostMean T good V k i G≤ε*s^2 := by
    simpa only [abs_abs] using degree_aux_signed_nominal_mass_L2 A T good k i G
      (fun j=>|w j|) ν f ε hν hF
  have hPoint (H : Graph) (hg : good (i+k) H) :
      (K H-μ)^2≤3*U H+6*δ^2*V H+(6*δ^2*s^2+3*(R H)^2) := by
    have h1 := hK H hg
    have h2 : |K H-μ|≤|P H-μ|+δ*Q H+R H := by
      calc
        _ = |(P H-μ)+(K H-P H)| := by congr 1; ring
        _ ≤ |P H-μ|+|K H-P H| := abs_add_le _ _
        _ ≤ _ := by dsimp [P,Q] at *; linarith only [h1]
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (K H-μ))
    have h4 := mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans h2)
    have hs1 : (K H-μ)^2≤(|P H-μ|+δ*Q H+R H)^2 := by
      simpa only [pow_two,abs_mul_abs_self] using h3.trans h4
    have hs2 : (|P H-μ|+δ*Q H+R H)^2≤
        3*U H+3*(δ*Q H)^2+3*(R H)^2 := by
      dsimp [U]
      nlinarith only [sq_nonneg (|P H-μ|-δ*Q H),sq_nonneg (δ*Q H-R H),
        sq_nonneg (R H-|P H-μ|),sq_abs (P H-μ)]
    have hs3 : (δ*Q H)^2≤2*δ^2*V H+2*δ^2*s^2 := by
      have h' : (Q H)^2≤2*(Q H-s)^2+2*s^2 := by nlinarith [sq_nonneg (Q H-2*s)]
      have hh := mul_le_mul_of_nonneg_left h' (sq_nonneg δ)
      dsimp [V]
      nlinarith only [hh]
    linarith only [hs1,hs2,hs3]
  have H := degree_gate_guarded_mean_final_mono T good _ _ k i G hPoint
  simp only [degree_gate_guarded_mean_add,guardedHostMean_mul] at H
  have hConst : guardedHostMean T good (fun _=>6*δ^2*s^2) k i G≤6*δ^2*s^2 := by
    have h := mul_le_mul_of_nonneg_left (degree_gate_guarded_mean_one_le T good k i G)
      (show 0≤6*δ^2*s^2 by positivity)
    simpa only [←guardedHostMean_mul,mul_one] using h
  have h1 := mul_le_mul_of_nonneg_left hV (show 0≤6*δ^2 by positivity)
  simp only [guardedHostMean_mul] at hConst
  change guardedHostMean T good (fun H=>(K H-μ)^2) k i G≤_
  nlinarith only [H,hU,hConst,h1,hR]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
