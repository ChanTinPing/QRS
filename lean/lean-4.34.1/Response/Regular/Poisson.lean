module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
@[expose] public section

open Filter Real
noncomputable section
namespace Response.Regular

def poissonAtom (r : ℝ) (i : ℕ) := exp (-r) * (r^i / i.factorial)
def likelihood (r a : ℝ) (i : ℕ) := exp (r*(1-a)) * a^i

theorem moment_series (r b c : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      poissonAtom r i * (exp c * b^i)) atTop (nhds (exp (c+r*(b-1)))) := by
  have h := ((NormedSpace.expSeries_div_hasSum_exp (r*b)).mul_left (exp (c-r))).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ, ← exp_add, show c-r+r*b=c+r*(b-1) by ring] at h
  refine h.congr fun n => Finset.sum_congr rfl fun i _ => ?_
  rw [poissonAtom, show c-r = -r+c by ring,exp_add,mul_pow]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

def box (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :=
  Fintype.piFinset (fun _ : I => Finset.range n)

def atom (r : I → ℝ) (x : I → ℕ) := ∏ i, poissonAtom (r i) (x i)
def tiltWord (r a : I → ℝ) (x : I → ℕ) := ∏ i, likelihood (r i) (a i) (x i)
def varCost (r a : I → ℝ) := ∑ i, r i * (a i - 1)^2
def invCost (r a : I → ℝ) := ∑ i, r i * (a i - 1)^2 / a i

omit [DecidableEq I] in
theorem tilt_positive (r a : I → ℝ) (ha : ∀ i, 0 < a i) (x : I → ℕ) :
    0 < tiltWord r a x :=
  Finset.prod_pos fun i _ => mul_pos (exp_pos _) (pow_pos (ha i) _)

omit [DecidableEq I] in
theorem atom_tilt (r a : I → ℝ) (x : I → ℕ) :
    atom (fun i => r i * a i) x = atom r x * tiltWord r a x := by
  unfold atom tiltWord
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold poissonAtom likelihood
  rw [show -(r i*a i) = -r i + r i*(1-a i) by ring, exp_add,mul_pow]
  ring

theorem box_moment (r b c : I → ℝ) :
    Tendsto (fun n => ∑ x ∈ box I n, atom r x * ∏ i, (exp (c i) * b i ^ x i))
      atTop (nhds (exp (∑ i, (c i+r i*(b i-1))))) := by
  rw [exp_sum]
  have h := tendsto_finsetProd (f := fun i n => ∑ j ∈ Finset.range n,
      poissonAtom (r i) j * (exp (c i) * b i^j))
    Finset.univ (fun i _ => moment_series (r i) (b i) (c i))
  refine h.congr fun n => ?_
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib

theorem box_prob (r : I → ℝ) :
    Tendsto (fun n => ∑ x ∈ box I n, atom r x) atTop (nhds 1) := by
  simpa using box_moment r (fun _ => 1) (fun _ => 0)

theorem box_second (r a : I → ℝ) :
    Tendsto (fun n => ∑ x ∈ box I n, atom r x * tiltWord r a x ^ 2)
      atTop (nhds (exp (varCost r a))) := by
  have h := box_moment r (fun i => a i ^ 2) (fun i => r i*(1-a i) + r i*(1-a i))
  have eq (i : I) : r i*(1-a i)+r i*(1-a i)+r i*(a i^2-1)=r i*(a i-1)^2 := by ring
  simp only [eq] at h
  refine h.congr fun n => Finset.sum_congr rfl fun x _ => ?_
  unfold tiltWord
  rw [← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold likelihood
  rw [exp_add,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 2,sq (exp _)]

theorem box_inverse (r a : I → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun n => ∑ x ∈ box I n, atom r x * (tiltWord r a x)⁻¹)
      atTop (nhds (exp (invCost r a))) := by
  have h := box_moment r (fun i => (a i)⁻¹) (fun i => -(r i*(1-a i)))
  have eq (i : I) : -(r i*(1-a i))+r i*((a i)⁻¹-1)=r i*(a i-1)^2/a i := by
    have := ha i
    field_simp
    ring
  simp only [eq] at h
  refine h.congr fun n => Finset.sum_congr rfl fun x _ => ?_
  simp [tiltWord, likelihood, exp_neg, mul_comm, ← Finset.prod_inv_distrib, inv_pow]


def credit (t L p q : ℝ) := 2*L*q + (t^2 - t^3*L⁻¹ - L^2)*p

theorem box_credit (r a : I → ℝ) (ha : ∀ i, 0 < a i) (t : ℝ) :
    Tendsto (fun n => ∑ x ∈ box I n, credit t (tiltWord r a x) (atom r x)
      (atom (fun i => r i*a i) x)) atTop
      (nhds (exp (varCost r a) + t^2*1 - t^3*exp (invCost r a))) := by
  have h := ((box_second r a).add ((box_prob r).const_mul (t^2))).sub
    ((box_inverse r a ha).const_mul (t^3))
  refine h.congr fun n => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [atom_tilt, credit]; ring

end Response.Regular
