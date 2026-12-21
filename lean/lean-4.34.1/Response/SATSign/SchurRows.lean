module

public import Response.SATSign.StoppingWeights
public import Response.SATSign.InverseBudget
@[expose] public section

namespace Response.SATSign.Schur
open Finset MeasureTheory Response.ER

def vInt (k : ℕ) : ℤ := witness.getD (min k 9) 0

def GAt (a : ℕ) : ℚ := G.getD a 0

theorem vInt_pos (k : ℕ) : 0<vInt k := by
  have h : ∀ j : Fin 10, 0 < witness.getD j.val 0 := by decide +kernel
  exact h ⟨min k 9,by omega⟩

theorem vInt_anti : Antitone vInt := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases hk : k<9
  · have h : ∀ j : Fin 9, witness.getD (j.val+1) 0 ≤ witness.getD j.val 0 := by decide +kernel
    unfold vInt
    rw [min_eq_left (show k+1≤9 by omega), min_eq_left (show k≤9 by omega)]
    exact h ⟨k,hk⟩
  · unfold vInt
    rw [min_eq_right (show 9≤k+1 by omega),min_eq_right (show 9≤k by omega)]

theorem GAt_formula {a : ℕ} (ha : a≤10) : GAt a = (bern a vInt 1).2 := by
  exact range_map_getD (n:=11) (k:=a) (by omega)

theorem GAt_pos (a : Fin 11) : 0 < GAt a := by decide +kernel +revert

theorem GAt_falls (a : Fin 10) : GAt (a.val+1) ≤ GAt a := by decide +kernel +revert

theorem binTest_continuous (a : ℕ) (f : ℕ → ℝ) :
    Continuous (fun p => binTest p a f) := by
  unfold binTest binMass
  fun_prop

theorem binTest_eval (a : ℕ) (val : ℕ → ℤ) (shift : ℕ) (p : ℝ) :
    (bernPolynomial a val shift).eval p = p^shift * binTest p a (fun t => val t) := by
  rw [bernPolynomial_eval]
  unfold binTest
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [binMass,pow_add]
  ring

noncomputable def armRow (ν : Law) (a : ℕ) : ℝ :=
  ∫ p, p.val * binTest p.val a (fun k => vInt k) ∂ν.toMeasure

theorem armRow_nonneg (ν : Law) (a : ℕ) : 0≤armRow ν a := by
  apply integral_nonneg
  intro p
  apply mul_nonneg p.property.1
  apply sum_nonneg
  intro k _
  exact mul_nonneg (Int.cast_nonneg (vInt_pos k).le) (binMass_nonneg p.property.1 p.property.2 _ _)

theorem armRow_antitone (ν : Law) : Antitone (armRow ν) := by
  intro a b hab
  apply integral_mono
  · exact Response.SAT.compact_int (continuous_subtypeVal.mul ((binTest_continuous _ _).comp continuous_subtypeVal))
  · exact Response.SAT.compact_int (continuous_subtypeVal.mul ((binTest_continuous _ _).comp continuous_subtypeVal))
  · intro p
    apply mul_le_mul_of_nonneg_left _ p.property.1
    exact binTest_antitone p.property.1 p.property.2 (fun i j h => by exact_mod_cast vInt_anti h) hab

theorem armRow_le_G {α : ℝ} (ρ : Law) (hρ : InOrbitLimits ρ) (hα : 0≤α)
    (hL : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ α)
    (hU : α ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ)) {a : ℕ} (ha : a≤10) :
    armRow (Response.SAT.armPrior (3*α/2) ρ) a ≤ (GAt a:ℝ) := by
  have h := (armBern_sound a vInt 1 ρ (by positivity : 0≤3*α/2) (by omega)
    (trueZ_of_prior ρ hρ hL hU)).2
  simp only [binTest_eval,pow_one] at h
  rw [GAt_formula ha]
  exact h

theorem waitTail_integral_lower {α : ℝ} (ρ : Law) (hρ : InOrbitLimits ρ) (hα : 0≤α)
    (hL : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ α)
    (hU : α ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ)) {a : ℕ} (ha : a≤10) (n : ℕ) :
    (bern a (fun k => if k<n+1 then 1 else 0) 0).1 ≤
      (∫ p,waitTail p.val n a ∂(Response.SAT.armPrior (3*α/2) ρ).toMeasure) := by
  have h := (armBern_sound a (fun k => if k<n+1 then 1 else 0) 0 ρ
    (by positivity : 0≤3*α/2) (by omega) (trueZ_of_prior ρ hρ hL hU)).1
  simpa only [binTest_eval,pow_zero,one_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,Nat.lt_succ_iff,waitTail] using h

theorem waitRow_measurable (n : ℕ) (g : ℕ → ℝ) : Measurable (fun p : UnitInterval => waitRow p.val n g) := by
  unfold waitRow waitMass binMass
  apply Measurable.tsum
  intro i
  fun_prop

theorem waitRow_nonneg {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (n : ℕ) {g : ℕ → ℝ} (hg : ∀ a, 0≤g a) : 0≤waitRow p n g := by
  apply tsum_nonneg
  intro a
  exact mul_nonneg (waitMass_nonneg hp hp' n a) (hg a)

theorem waitRow_le_zero {p : ℝ} (hp : 0<p) (hp' : p≤1)
    (n : ℕ) {g : ℕ → ℝ} (hg : Antitone g) (hg0 : ∀ a, 0≤g a) : waitRow p n g ≤ g 0 := by
  simpa using waitRow_cap hp hp' n 0 hg hg0 (G:=fun _ => g 0) (fun a ha => by
    have : a=0 := by omega
    rw [this])

noncomputable def transverseRow (ν : Law) (n : ℕ) : ℝ :=
   ∫ p, waitRow p.val n (armRow ν) ∂ν.toMeasure

theorem transverseRow_nonneg (ν : Law) (n : ℕ) : 0 ≤ transverseRow ν n := by
  apply integral_nonneg
  intro p
  exact waitRow_nonneg p.property.1 p.property.2 n (armRow_nonneg ν)

theorem transverseRow_integrable (ν : Law) (hν : ∀ᵐ p ∂ν.toMeasure, 0 < p.val) (n : ℕ) :
    Integrable (fun p => waitRow p.val n (armRow ν)) ν.toMeasure := by
  apply (integrable_const (armRow ν 0)).mono' (waitRow_measurable n _).aestronglyMeasurable
  filter_upwards [hν] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (waitRow_nonneg hp.le p.property.2 n (armRow_nonneg ν))]
  exact waitRow_le_zero hp p.property.2 n (armRow_antitone ν) (armRow_nonneg ν)

end Response.SATSign.Schur
