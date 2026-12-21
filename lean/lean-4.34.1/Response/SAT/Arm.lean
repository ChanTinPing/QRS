module

public import Response.ER.Mean
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval wild)

abbrev Input := UnitInterval × UnitInterval
def stay (p : Input) := 1 - p.1.val*p.2.val

theorem stay_mem (p : Input) : stay p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left p.2.property.1 p.1.property.2).trans p.2.property.2),
    sub_le_self _ (mul_nonneg p.1.property.1 p.2.property.1)⟩

def independent (P Q : Law) := P.toMeasure.prod Q.toMeasure

instance independent_prob (P Q : Law) : IsProbabilityMeasure (independent P Q) := by
  unfold independent
  infer_instance

theorem pair_mean (P Q : Law) :
    (∫ p, stay p ∂independent P Q) = 1 - wild P * wild Q := by
  have hi : Integrable (fun p : Input => p.1.val*p.2.val) (independent P Q) :=
    (show Continuous (fun p : Input => p.1.val*p.2.val) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold stay
  rw [integral_sub (integrable_const _) hi]
  simp only [integral_const,probReal_univ,one_smul]
  unfold independent wild
  rw [integral_prod_mul (fun u : UnitInterval => u.val) (fun u : UnitInterval => u.val)]

variable {j : ℕ}

def arm (p : Fin j → Input) := ∏ i, stay (p i)

theorem arm_mem (p : Fin j → Input) : arm p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun _ _ => (stay_mem _).1),
   prod_le_one₀ (fun _ _ => (stay_mem _).1) (fun _ _ => (stay_mem _).2)⟩

theorem arm_cts : Continuous (arm (j := j)) := by
  unfold arm stay
  apply continuous_finsetProd
  intro i _
  fun_prop

def armLaw (P Q : Fin j → Law) := Measure.pi (fun i => independent (P i) (Q i))

instance arm_prob (P Q : Fin j → Law) : IsProbabilityMeasure (armLaw P Q) := by
  unfold armLaw
  infer_instance

def base (P Q : Fin j → Law) := ∏ i, (1 - wild (P i) * wild (Q i))

theorem arm_mean (P Q : Fin j → Law) :
    (∫ p, arm p ∂armLaw P Q) = base P Q := by
  unfold arm armLaw base
  rw [integral_fin_nat_prod_eq_prod (fun _ p => stay p)]
  simp only [pair_mean]

theorem base_pos (P Q : Fin j → Law) (hp : ∀ i, wild (P i) < 1)
    (hq : ∀ i, wild (Q i) < 1) : 0 < base P Q := by
  apply prod_pos
  intro i _
  have hq' : 0 ≤ wild (Q i) := integral_nonneg fun u => u.property.1
  exact sub_pos.mpr ((mul_le_of_le_one_left hq' (hp i).le).trans_lt (hq i))
end Response.SAT
