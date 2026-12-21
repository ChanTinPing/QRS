module

public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousMarginalFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical BigOperators
noncomputable section

private theorem effective_proxy_factorial_monotone {a b : ℕ} (h : a≤b) :
    a.factorial≤b.factorial := by
  induction b with
  | zero =>
    have : a=0 := by omega
    simp [this]
  | succ b ih =>
    by_cases hh : a≤b
    · refine (ih hh).trans ?_
      rw [Nat.factorial_succ]
      have := Nat.mul_le_mul_right b.factorial (show 1≤b+1 by omega)
      simpa only [one_mul] using this
    · have : a=b+1 := by omega
      simp [this]

set_option maxHeartbeats 9500000 in
/-- All homogeneous sectors use the same one-clock mass. The lost
shared arrival floor appears only on the joint terms. The independent
product retains both factorials until using the larger rank. -/
theorem effective_proxy_homogeneous_positive_bills_factorial
    (L : ℕ) {D q₀ : ℝ} (hD : 0<D) (hq₀ : 0<q₀) (hq₁ : q₀≤1)
    (hLower : ∀ a∈Icc (0:ℝ) 1,q₀≤offLifetimeTail (effectiveProxyHomogeneousLife D) a)
    (t s : ℝ) :
    let μ := fun _ : Fin L=>clockMeasure
    let ν := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
    let V := (paidWindowMass D 1)^L/((L/2).factorial:ℝ)
    effectiveProxyPositiveMainBill μ ν t s≤((2*(L:ℝ)+1)/q₀)*V ∧
    effectiveProxyIndepOverlapBill μ ν t s≤((L:ℝ)+1)^2*V := by
  classical
  intro μ ν V
  let P := (Measure.pi μ).prod (Measure.pi ν)
  let w := paidWindowMass D 1
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : ∀ i,IsProbabilityMeasure (μ i) := fun _=>by unfold μ;infer_instance
  letI : ∀ i,IsProbabilityMeasure (ν i) := fun _=>by unfold ν;infer_instance
  have hw : 0≤w ∧ w≤1 := by
    unfold w paidWindowMass
    have h₁ : 0<(1+2*D*1:ℝ) := by positivity
    constructor
    · exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0<2*D)).2
      have := Real.log_le_sub_one_of_pos h₁
      linarith
  have hV : 0≤V := by unfold V; exact div_nonneg (pow_nonneg hw.1 _) (by positivity)
  have hJ (k l : ℕ) (hkl : L≤k+l) :
      effectiveProxyProbeProbability μ ν k l t s≤V/q₀ := by
    apply (le_div_iff₀ hq₀).2
    rw [mul_comm]
    exact effective_proxy_homogeneous_joint_factorial hkl (show L/2≤L by omega)
      (by omega) hD hq₀.le hq₁ hLower t s
  have hLeft (k : Fin (L+1)) :
      (P (EffectiveLeftProbeEvent k.val t)).toReal≤w^k.val/(k.val.factorial:ℝ) := by
    unfold P
    rw [effective_probe_left_probability_integral]
    exact effective_proxy_homogeneous_marginal_factorial_integral
      (show k.val≤L by omega) hD (Equiv.refl (Fin L)) t
  have hRight (l : Fin (L+1)) :
      (P (EffectiveRightProbeEvent l.val s)).toReal≤w^l.val/(l.val.factorial:ℝ) := by
    unfold P
    rw [effective_probe_right_probability_integral]
    unfold ν
    simp_rw [effective_proxy_homogeneous_right_weight_reflect]
    let r : Fin L≃Fin L := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
    exact effective_proxy_homogeneous_marginal_factorial_integral
      (show l.val≤L by omega) hD r s
  have hDup (k l : Fin (L+1)) (hkl : L+1≤k.val+l.val) :
      (P (EffectiveLeftProbeEvent k.val t)).toReal*
        (P (EffectiveRightProbeEvent l.val s)).toReal≤V := by
    refine (mul_le_mul (hLeft k) (hRight l) ENNReal.toReal_nonneg
      (div_nonneg (pow_nonneg hw.1 _) (by positivity))).trans ?_
    have hFac : ((L/2).factorial:ℝ)≤(k.val.factorial:ℝ)*(l.val.factorial:ℝ) := by
      have h₁ : (1:ℝ)≤(k.val.factorial:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos k.val))
      have h₂ : (1:ℝ)≤(l.val.factorial:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos l.val))
      by_cases hk : L/2≤k.val
      · have hi : ((L/2).factorial:ℝ)≤(k.val.factorial:ℝ) := by
          exact_mod_cast (effective_proxy_factorial_monotone hk)
        calc
          _ ≤ (k.val.factorial:ℝ) := hi
          _ ≤ _ := by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left h₂ (show 0≤(k.val.factorial:ℝ) by positivity)
      · have hl : L/2≤l.val := by omega
        have hi : ((L/2).factorial:ℝ)≤(l.val.factorial:ℝ) := by
          exact_mod_cast (effective_proxy_factorial_monotone hl)
        calc
          _ ≤ (l.val.factorial:ℝ) := hi
          _ ≤ _ := by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right h₁ (show 0≤(l.val.factorial:ℝ) by positivity)
    rw [div_mul_div_comm,←pow_add]
    calc
      _ ≤ w^L/((k.val.factorial:ℝ)*(l.val.factorial:ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one hw.1 hw.2 (by omega)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hw.1 _) (by positivity) hFac
  constructor
  · unfold effectiveProxyPositiveMainBill
    calc
      _ ≤ (∑ _k : Fin (L+1),V/q₀)+(∑ _j : Fin L,V/q₀) := by
        apply add_le_add <;> apply sum_le_sum
        · intro k _
          exact hJ _ _ (by omega)
        · intro j _
          exact hJ _ _ (by have h := Fin.val_rev j; have hj := j.isLt; omega)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
          Nat.cast_one]; ring
  · unfold effectiveProxyIndepOverlapBill
    dsimp only
    calc
      _ ≤ ∑ _k : Fin (L+1),∑ _l : Fin (L+1),V := by
        apply sum_le_sum
        intro k _
        apply sum_le_sum
        intro l _
        split
        · rename_i h
          exact hDup k l h
        · exact hV
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
          Nat.cast_one]; ring

#print axioms effective_proxy_homogeneous_positive_bills_factorial
end
end JSP960.TrueFourCycle
