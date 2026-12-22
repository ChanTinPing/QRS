module

public import CriticalQueryTripleGeometricLedger
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

/-!
# Bounded-depth domination also works on the slightly supercritical side
A strictly subcritical auxiliary Bernoulli rate is not needed if an
independently established true height cap HR is available. At rate
ν≤1+C/R every path of length at most HR has weight at most exp(CH), so the
same 'one pinned length' bound holds on all bounded-depth genealogy records.
-/
namespace JSP960.CriticalQuery.TripleGenealogy
open Finset
noncomputable section

theorem near_critical_pow_le (ν C H R : ℝ) (l : ℕ)
    (hν : 0 ≤ ν) (hR : 0 < R) (hC : 0 ≤ C)
    (hνU : ν ≤ 1+C/R) (hdepth : (l : ℝ) ≤ H*R) :
    ν^l ≤ Real.exp (C*H) := by
  have h := hνU.trans (by simpa only [add_comm] using Real.add_one_le_exp (C/R))
  apply (pow_le_pow_left₀ hν h l).trans
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have hR' : R ≠ 0 := hR.ne'
  have hC' : 0 ≤ C/R := div_nonneg hC hR.le
  have hh := mul_le_mul_of_nonneg_left hdepth hC'
  have he : (C/R)*(H*R) = C*H := by field_simp [hR']
  rw [he] at hh
  simpa only [mul_comm (C/R) (l : ℝ)] using hh

theorem pinned_cap_geometic (U : Finset ℕ) (offset : ℤ) (ν M : ℝ)
    (hM : 0 ≤ M) (hνM : ∀ l∈U, ν^l ≤ M) :
    ∑ l ∈ U.filter (depthBand offset), ν^l ≤ 3*M := by
  have hs := sum_le_sum (s := U.filter (depthBand offset))
    (fun l hl => hνM l (mem_filter.mp hl).1)
  simp only [sum_const,nsmul_eq_mul] at hs
  apply hs.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast depthBand_fiber_card U offset) hM

/-- Uniform finite-length witness bound with d other free coordinates.
This version applies even to a small positive near-critical drift. -/
theorem bounded_depth_pinned_shape (d L : ℕ) (ν C H R A : ℝ)
    (hν : 0 ≤ ν) (hR : 0 < R) (hC : 0 ≤ C) (hνU : ν ≤ 1+C/R)
    (hD : (L : ℝ) ≤ H*R) (hA : 0 ≤ A)
    (offset : (Fin d → Fin L) → ℤ) (w : (Fin d → Fin L) → ℕ → ℝ)
    (hw : ∀ v l, l ∈ (range L).filter (depthBand (offset v)) →
      w v l ≤ A*ν^l*(∏ i, ν^(v i).val)) :
    (∑ v : Fin d → Fin L, ∑ l ∈ (range L).filter (depthBand (offset v)), w v l) ≤
      3*A*Real.exp (C*H)*((L : ℝ)*Real.exp (C*H))^d := by
  classical
  let M := Real.exp (C*H)
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hpow (l : ℕ) (hl : l < L) : ν^l ≤ M :=
    near_critical_pow_le ν C H R l hν hR hC hνU
      ((by exact_mod_cast hl.le : (l : ℝ)≤L).trans hD)
  have hb (v : Fin d→Fin L) : ∏ i, ν^(v i).val ≤ M^d := by
    have hh := prod_le_prod₀ (f := fun i => ν^(v i).val) (g := fun _ => M)
      (s := (univ : Finset (Fin d))) (fun i _ => pow_nonneg hν _) (fun i _ => hpow _ (v i).isLt)
    simpa only [prod_const,card_univ,Fintype.card_fin] using hh
  have hx (v : Fin d→Fin L) :
      (∑ l ∈ (range L).filter (depthBand (offset v)), w v l) ≤ 3*A*M*M^d := by
    calc
      _ ≤ ∑ l ∈ (range L).filter (depthBand (offset v)), A*ν^l*(∏ i, ν^(v i).val) :=
        sum_le_sum (hw v)
      _ = A*(∑ l ∈ (range L).filter (depthBand (offset v)), ν^l)*(∏ i, ν^(v i).val) := by
        rw [← sum_mul,← mul_sum]
      _ ≤ A*(3*M)*M^d := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pinned_cap_geometic (range L) (offset v) ν M hM
            (fun l hl => hpow l (mem_range.mp hl))) hA
        · exact hb v
        · positivity
        · positivity
      _ = _ := by ring
  calc
    _ ≤ ∑ _v : Fin d→Fin L, 3*A*M*M^d := sum_le_sum fun v _ => hx v
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,mul_pow]
      change _ = 3*A*M*((L : ℝ)^d*M^d)
      ring

#print axioms near_critical_pow_le
#print axioms bounded_depth_pinned_shape
end
end JSP960.CriticalQuery.TripleGenealogy

