module

public import SATDotMomentCore
@[expose] public section

/-! A finite Gram lower tangent for the actual independent report, with
no assumption of finite support of its probability law. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Real Filter
open Response.ER (UnitInterval)
open Response.SAT
open scoped BigOperators Topology

def kernel (u v : Input) : ℝ :=
  (1-√(1-u.2.val*v.2.val))^2 * rootPrice (avoid u.1 v.1)

theorem kernel_meas : Measurable (fun z : Input × Input => kernel z.1 z.2) := by
  unfold kernel rootPrice avoid stay
  fun_prop

theorem read_diagonal (ν : ChannelLaw) :
    gramDiagonal ν = ∫ z : Input × Input, kernel z.1 z.2 ∂coupled ν ν := by
  change (∫ z : Input, (1-√z.2.val)^2 * rootPrice z.1 ∂
    (coupled ν ν).map (pairWith avoid)) = _
  rw [integral_map_of_stronglyMeasurable (pair_cont avoid_cont).measurable]
  · rfl
  · unfold rootPrice
    fun_prop

variable {ι J : Type} [Fintype ι] [Fintype J]

def atomMoment (atom : J → Input) (mass : J → ℝ) (f : Input → ℝ) : ℝ :=
  ∑ j, mass j * f (atom j)

def finiteKernel (f : ι → C(Input,ℝ)) (u v : Input) : ℝ :=
  ∑ i, f i u*f i v

theorem finite_support_tangent (ν : ChannelLaw) (f : ι → C(Input,ℝ))
    (atom : J → Input) (mass : J → ℝ) :
    2*(∫ u, atomMoment atom mass (finiteKernel f u) ∂ν.toMeasure) ≤
      (∫ z : Input × Input, finiteKernel f z.1 z.2 ∂coupled ν ν) +
        atomMoment atom mass (fun u => atomMoment atom mass (finiteKernel f u)) := by
  classical
  let E : ι → ℝ := fun i => ∫ u, f i u ∂ν.toMeasure
  let T : ι → ℝ := fun i => atomMoment atom mass (f i)
  have hcross {u : Input} :
      atomMoment atom mass (finiteKernel f u) = ∑ i, f i u*T i := by
    dsimp only [T]
    unfold atomMoment finiteKernel
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hC : (∫ u, atomMoment atom mass (finiteKernel f u) ∂ν.toMeasure)
      = ∑ i, E i*T i := by
    simp_rw [hcross]
    rw [integral_finsetSum]
    · simp only [integral_mul_const, E]
    · intro i _
      exact (compact_int (f i).continuous).mul_const (T i)
  have hI : (∫ z : Input × Input, finiteKernel f z.1 z.2 ∂coupled ν ν) =
      ∑ i, E i*E i := by
    unfold finiteKernel
    rw [integral_finsetSum]
    · simp only [coupled, integral_prod_mul, E]
    · intro i _
      exact compact_int (((f i).continuous.comp continuous_fst).mul
        ((f i).continuous.comp continuous_snd))
  have hT : atomMoment atom mass (fun u => atomMoment atom mass (finiteKernel f u)) =
      ∑ i, T i*T i := by
    change (∑ j, mass j * atomMoment atom mass (finiteKernel f (atom j))) = _
    simp_rw [hcross, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold T atomMoment
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hC,hI,hT,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (E i-T i)]

#print axioms finite_support_tangent
#print axioms read_diagonal
end Response.SATSign.DotMoment
