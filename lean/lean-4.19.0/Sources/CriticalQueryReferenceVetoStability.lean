module

public import CriticalQueryReferenceTriangleDiscoveries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section

theorem one_sub_pow_le_n_mul (a : ℝ) (h0 : 0≤a) (h1 : a≤1) (m : ℕ) :
    1-a^m≤(m:ℝ)*(1-a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ]
    have hh := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n:=m)) (sub_nonneg.mpr h1)
    nlinarith only [hh,ih]

theorem power_antitone_gap (a : ℝ) (h0 : 0≤a) (h1 : a≤1) {k m : ℕ} (h : k≤m) :
    |a^k-a^m|≤((m-k:ℕ):ℝ)*(1-a) := by
  have hm : m=k+(m-k) := by omega
  have hEq : a^k-a^m=a^k*(1-a^(m-k)) := by nth_rw 1 [hm]; rw [pow_add]; ring
  have hh : 0≤1-a^(m-k) := sub_nonneg.mpr (pow_le_one₀ h0 h1)
  rw [hEq,abs_of_nonneg (mul_nonneg (pow_nonneg h0 _) hh)]
  exact (mul_le_of_le_one_left hh (pow_le_one₀ h0 h1)).trans (one_sub_pow_le_n_mul a h0 h1 _)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem triangleRoster_residual_gap (R D : Finset V) :
    R.card.choose 3-(R\D).card.choose 3≤D.card*R.card.choose 2 := by
  have hSub : triangleRoster (R\D)⊆triangleRoster R :=
    fun t ht => mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans sdiff_subset,(mem_powersetCard.mp ht).2⟩
  have H : triangleRoster R\triangleRoster (R\D)=
      (triangleRoster R).filter (fun t => ¬Disjoint t D) := by
    ext t
    simp only [mem_sdiff,mem_filter]
    constructor
    · rintro ⟨ht,hMiss⟩
      refine ⟨ht,fun hDis => hMiss (mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp ht).2⟩)⟩
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_powersetCard.mp ht).1 hv,fun hu => (disjoint_left.mp hDis) hv hu⟩
    · rintro ⟨ht,hInt⟩
      refine ⟨ht,fun H' => hInt (disjoint_left.mpr ?_)⟩
      intro v hv hu
      exact (mem_sdiff.mp ((mem_powersetCard.mp H').1 hv)).2 hu
  have hBound := touched_triangle_templates_card R D
  rw [←H,card_sdiff_of_subset hSub] at hBound
  simpa only [triangleRoster,card_powersetCard] using hBound

set_option maxHeartbeats 1400000 in
theorem er_triangle_free_residual_near_common (R D : Finset V) (q : ℝ)
    (hp : 0≤q) (hq : q≤1) :
    |eventProb (bitField (E:=Finset V) q hp hq) (erTriangleFree (R\D))-
        (1-q^3)^R.card.choose 3|≤
      (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)+
        ((D.card:ℝ)*(R.card.choose 2:ℝ))*q^3 := by
  let p := bitField (E:=Finset V) q hp hq
  let E := fun S : Finset V => (S.card.choose 3:ℝ)*(3*(S.card:ℝ))*(q^5+q^6)
  have hw : (R\D).card≤R.card := card_le_card sdiff_subset
  have hc : ((R\D).card.choose 3:ℝ)≤(R.card.choose 3:ℝ) := by
    exact_mod_cast Nat.choose_le_choose _ hw
  have he : E (R\D)≤E R := by
    unfold E
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul hc
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (by norm_num))
      (by positivity) (by positivity)
  have h1 := (er_triangle_free_product_approx (R\D) q hp hq).trans he
  have ha₀ : 0≤1-q^3 := sub_nonneg.mpr (pow_le_one₀ hp hq)
  have ha₁ : 1-q^3≤1 := by linarith only [pow_nonneg hp 3]
  have h2 := power_antitone_gap (1-q^3) ha₀ ha₁ (Nat.choose_le_choose 3 hw)
  have hD := triangleRoster_residual_gap R D
  have hp3 : 0≤q^3 := pow_nonneg hp _
  have h2' : |(1-q^3)^(R\D).card.choose 3-(1-q^3)^R.card.choose 3|
      ≤((D.card:ℝ)*(R.card.choose 2:ℝ))*q^3 := by
    refine h2.trans ?_
    rw [show 1-(1-q^3)=q^3 by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hp3
  rw [show eventProb p (erTriangleFree (R\D))-(1-q^3)^R.card.choose 3 =
        (eventProb p (erTriangleFree (R\D))-(1-q^3)^(R\D).card.choose 3)+
          ((1-q^3)^(R\D).card.choose 3-(1-q^3)^R.card.choose 3) by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2')

theorem positive_veto_product_lb (u : ℝ) (h0 : 0≤u) (h1 : u≤1/2) (m : ℕ) :
    Real.exp (-(2*(m:ℝ)*u))≤(1-u)^m := by
  have hPos : 0<1-u := by linarith only [h1]
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
  rw [Real.log_inv] at H
  have hI : (1-u)⁻¹-1≤2*u := by
    rw [←one_div,div_sub_one hPos.ne']
    apply (div_le_iff₀ hPos).mpr
    have HH := mul_le_mul_of_nonneg_left h1 h0
    nlinarith only [HH]
  have hlog : -(2*u)≤Real.log (1-u) := by linarith only [H,hI]
  have hM := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
  have hE := Real.exp_le_exp.mpr hM
  rw [Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log hPos] at hE
  rw [show -(2*(m:ℝ)*u)=(m:ℝ)*(-(2*u)) by ring]
  simpa only [Real.exp_natCast_mul] using hE

end
end JSP960.CriticalQuery.Reference
