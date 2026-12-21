module

public import Response.ERLower.MissingState
@[expose] public section

/-! Average the exact *conditioned* missing-set law over the genuine
Poisson number of bare inputs. This is not the collapsed distribution
from first averaging the input law and then conditioning. -/
open Finset Real Response.ER Response.ER.Probe MeasureTheory
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower

theorem continuous_missing_weight {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (a : State k) :
    Continuous (fun u : Fin j → UnitInterval => (conditionalMissing hk (inputs u) (inputs_mem u)).w a) :=
  (continuous_payoff j (validAtom a)).div (continuous_Z hk j) (fun u => (z_pos hk u).ne')

theorem missing_integrable {k : ℕ} (hk : 2 ≤ k) (P : Law) (j : ℕ) (a : State k) :
    Integrable (fun u : Fin j → UnitInterval => (conditionalMissing hk (inputs u) (inputs_mem u)).w a)
      (listLaw P j) := by
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
  exact (continuous_missing_weight hk j a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def degreeMissing {k : ℕ} (hk : 2 ≤ k) (P : Law) (j : ℕ) : Probe.Law (State k) where
  w a := ∫ u : Fin j → UnitInterval, (conditionalMissing hk (inputs u) (inputs_mem u)).w a ∂listLaw P j
  nonneg a := integral_nonneg (fun u => (conditionalMissing hk (inputs u) (inputs_mem u)).nonneg a)
  total := by
    have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
    rw [← integral_finsetSum _ (fun a _ => missing_integrable hk P j a)]
    simp_rw [(conditionalMissing hk (inputs _) (inputs_mem _)).total]
    simp

theorem degreeMissing_read {k : ℕ} (hk : 2 ≤ k) (P : Law) (j : ℕ) (f : State k → ℝ) :
    avg (degreeMissing hk P j) f =
      ∫ u : Fin j → UnitInterval, avg (conditionalMissing hk (inputs u) (inputs_mem u)) f ∂listLaw P j := by
  unfold avg degreeMissing
  rw [integral_finsetSum _ (fun a _ => (missing_integrable hk P j a).mul_const _)]
  simp only [integral_mul_const]

theorem missing_mass_summable {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (P : Law) (a : State k) :
    Summable (fun j => poissonMass d j*(degreeMissing hk P j).w a) := by
  apply Summable.of_nonneg_of_le _ _ (mass_total hd).summable
  · exact fun j => mul_nonneg (mass_nonneg hd j) ((degreeMissing hk P j).nonneg a)
  · intro j
    apply mul_le_of_le_one_right (mass_nonneg hd j)
    rw [← (degreeMissing hk P j).total]
    exact Finset.single_le_sum (fun t _ => (degreeMissing hk P j).nonneg t) (mem_univ a)

def poissonMissing {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (P : Law) : Probe.Law (State k) where
  w a := ∑' j, poissonMass d j*(degreeMissing hk P j).w a
  nonneg a := tsum_nonneg (fun j => mul_nonneg (mass_nonneg hd j) ((degreeMissing hk P j).nonneg a))
  total := by
    have h := hasSum_sum (s:= (univ : Finset (State k)))
      (fun a _ => (missing_mass_summable hk hd P a).hasSum)
    simp only [← mul_sum,(degreeMissing hk P _).total,mul_one] at h
    exact h.unique (mass_total hd)

theorem poissonMissing_read {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (P : Law) (f : State k → ℝ) :
    HasSum (fun j => poissonMass d j *
        ∫ u : Fin j → UnitInterval, avg (conditionalMissing hk (inputs u) (inputs_mem u)) f ∂listLaw P j)
      (avg (poissonMissing hk hd P) f) := by
  have h := hasSum_sum (s:= (univ : Finset (State k)))
    (fun a _ => ((missing_mass_summable hk hd P a).hasSum).mul_right (f a))
  have hh (j : ℕ) : (∑ a,poissonMass d j*(degreeMissing hk P j).w a*f a) =
      poissonMass d j*avg (degreeMissing hk P j) f := by
    simp only [avg,mul_sum,mul_assoc]
  apply h.congr_fun
  intro j
  rw [hh,degreeMissing_read]

theorem poissonMissing_pair {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (P : Law) {a b : Fin k} (hab : a≠b) :
    avg (poissonMissing hk hd P) (presentPair a b) = pairAbsence k d P := by
  have h := poissonMissing_read hk hd P (presentPair a b)
  have h' : HasSum (fun j => poissonMass d j *
      (∫ u, avoiding k 2 (inputs u)/Z k (inputs u) ∂listLaw P j))
      (avg (poissonMissing hk hd P) (presentPair a b)) := by
    apply h.congr_fun
    intro j
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    have e : presentPair a b = missed ({a,b} : State k) := by funext t; simp [presentPair,hab]
    change avoiding k 2 (inputs u)/Z k (inputs u) =
      avg (conditionalMissing hk (inputs u) (inputs_mem u)) (presentPair a b)
    rw [e]
    exact (conditionalMissing_pair hk _ _ hab).symm
  exact h'.tsum_eq.symm

theorem poissonMissing_soft {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (P : Law) :
    avg (poissonMissing hk hd P) many = wild (transform hk hd P) := by
  have h := poissonMissing_read hk hd P (@many k)
  apply h.unique
  apply (mean_transform hk hd P (f:=fun u => (u:ℝ)) continuous_subtypeVal).congr_fun
  intro j
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  exact conditionalMissing_soft hk _ _

end Response.ERLower

#print axioms Response.ERLower.poissonMissing_pair
#print axioms Response.ERLower.poissonMissing_soft
