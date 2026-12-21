module

public import Response.ER.Operator
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
@[expose] public section
open Real Finset Filter
open scoped Topology
noncomputable section
namespace Response.ER
open BoundedContinuousFunction

variable {V Ω Γ : Type} {k : ℕ}

/-- Discrete topology makes the bounded function space the space of all
bounded tests on ensembles. -/
instance : TopologicalSpace (Ensemble V k) := ⊥
instance : DiscreteTopology (Ensemble V k) := ⟨rfl⟩
abbrev Obs (V : Type) (k : ℕ) := Ensemble V k →ᵇ ℝ
abbrev Action (V : Type) (k : ℕ) := Obs V k →L[ℝ] Obs V k

def payoff (V : Type) (k m : ℕ) : Obs V k :=
  mkOfBound ⟨survival m,continuous_of_discreteTopology⟩ 1 (by
    intro x y
    rw [Real.dist_eq,abs_le]
    change -1 ≤ survival m x - survival m y ∧ survival m x - survival m y ≤ 1
    have hx := survival_mem m x
    have hy := survival_mem m y
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])

def act [Fintype Ω] (T : Trial V k Ω) : Action V k :=
  LinearMap.mkContinuous
    ({ toFun := fun f : Obs V k => f.compContinuous ⟨advance T,continuous_of_discreteTopology⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Obs V k →ₗ[ℝ] Obs V k) 1
    (by
      intro f
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      exact fun E => norm_coe_le_norm f (advance T E))

theorem act_apply [Fintype Ω] (T : Trial V k Ω) (f : Obs V k) (E : Ensemble V k) :
    act T f E = f (advance T E) := rfl

theorem act_comm [Fintype Ω] [Fintype Γ] (T : Trial V k Ω) (U : Trial V k Γ) :
    Commute (act T) (act U) := by
  apply ContinuousLinearMap.ext
  intro f
  apply BoundedContinuousFunction.ext
  intro E
  exact congrArg f (advance_comm U T E)

section Algebra
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

def flow (t : ℝ) (A : R) := Real.exp (-t) • NormedSpace.exp (t • A)

theorem flow_series (t : ℝ) (A : R) :
    HasSum (fun n => poissonMass t n • A^n) (flow t A) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A)
  apply (h.const_smul (Real.exp (-t))).congr_fun
  intro n
  rw [NormedSpace.expSeries_apply_eq,smul_pow,smul_smul,smul_smul]
  congr 1
  unfold poissonMass
  ring

theorem flow_split {a b t : ℝ} {A B C : R} (ht : t = a+b)
    (he : t • C = a • A + b • B) (hc : Commute A B) :
    flow t C = flow a A * flow b B := by
  let _ : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ _
  unfold flow
  rw [he,NormedSpace.exp_add_of_commute ((hc.smul_left a).smul_right b),ht,
    neg_add,Real.exp_add,smul_mul_assoc,mul_smul_comm,smul_smul]

end Algebra

theorem flow_apply (t : ℝ) (A : Action V k) (f : Obs V k) (E : Ensemble V k) :
    HasSum (fun n => poissonMass t n * ((A^n) f) E) (flow t A f E) := by
  have h₁ := (ContinuousLinearMap.apply ℝ (Obs V k) f).hasSum (flow_series t A)
  exact (evalCLM ℝ E).hasSum h₁

end Response.ER
