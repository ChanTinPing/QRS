module

public import Response.SATModel.Rebate
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Algebra.QuadraticDiscriminant
@[expose] public section

/-!
# From raw observations to continuous response forms

A kernel tested on all signed lists of observations extends to the
completion of their span. Both inequalities in the sandwich, including
the PSD order between *distinct* response forms, survive separately.
No assumption is made on the rank of a finite list of observations.
-/
noncomputable section
namespace Response.SATModel.Field
open Finsupp Finset Real

theorem quadratic_price {a b c : ℝ} (h : ∀ x : ℝ, 0 ≤ a * (x*x) + 2*b*x + c) :
    b^2 ≤ a*c := by
  have hh := discrim_le_zero h
  unfold discrim at hh
  linarith

namespace Bridge
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} {k m : ι → ι → ℝ}

abbrev combine (v : ι → E) := linearCombination ℝ v
abbrev form (k : ι → ι → ℝ) :=
  linearCombination ℝ (fun i => linearCombination ℝ (k i))

theorem value (k : ι → ι → ℝ) (x y : ι →₀ ℝ) :
    form k x y = ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * k i j := by
  simp only [form,linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem value_diag (k : ι → ι → ℝ) (x : ι →₀ ℝ) :
    form k x x = bill k (fun i : x.support => x i) Subtype.val := by
  rw [value,bill,quad]
  refine (sum_coe_sort x.support (fun i => ∑ j ∈ x.support, x i*x j*k i j)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact (sum_coe_sort x.support (fun j => x i * x j * k i j)).symm

theorem symmetric (hk : ∀ i j, k i j = k j i) (x y : ι →₀ ℝ) :
    form k x y = form k y x := by
  rw [value,value,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hk]; ring

theorem unit (v : ι → E) (i : ι) : combine v (single i 1) = v i := by
  rw [combine,linearCombination_single,one_smul]

theorem bound (hs : ∀ i j, k i j = k j i)
    (he : ∀ x, 0 ≤ form k x x ∧ form k x x ≤ ‖combine v x‖^2)
    (x y : ι →₀ ℝ) : ‖form k x y‖ ≤ ‖combine v x‖ * ‖combine v y‖ := by
  have hc : (form k x y)^2 ≤ form k x x * form k y y := by
    apply quadratic_price
    intro t
    have hp := (he (t • x + y)).1
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,symmetric hs y x] at hp
    linarith
  have hu := mul_le_mul (he x).2 (he y).2 (he y).1 (sq_nonneg _)
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rw [sq_abs,mul_pow];exact hc.trans hu) (by positivity)

abbrev liftRows (v : ι → E) (k : ι → ι → ℝ) :=
  linearCombination ℝ (fun i => (linearCombination ℝ (k i)).extendOfNorm (combine v))

abbrev lift (v : ι → E) (k : ι → ι → ℝ) := (liftRows v k).extendOfNorm (combine v)

theorem agrees (hd : DenseRange (combine v))
    (hs : ∀ i j, k i j = k j i)
    (he : ∀ x, 0 ≤ form k x x ∧ form k x x ≤ ‖combine v x‖^2)
    (x y : ι →₀ ℝ) : lift v k (combine v x) (combine v y) = form k x y := by
  have ha (i : ι) (z : ι →₀ ℝ) :
      (linearCombination ℝ (k i)).extendOfNorm (combine v) (combine v z) =
      linearCombination ℝ (k i) z := by
    apply LinearMap.extendOfNorm_eq hd
    use ‖v i‖
    intro w
    simpa only [form,linearCombination_single,one_smul,unit] using bound hs he (single i 1) w
  have hb (w z : ι →₀ ℝ) : liftRows v k w (combine v z) = form k w z := by
    unfold liftRows form
    rw [linearCombination_apply ℝ w, linearCombination_apply ℝ w]
    simp only [Finsupp.sum,_root_.sum_apply,_root_.smul_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,ha]
  have hc (w : ι →₀ ℝ) : ‖liftRows v k w‖ ≤ 1 * ‖combine v w‖ := by
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    apply hd.induction_on z (p := fun z => ‖liftRows v k w z‖ ≤ ‖combine v w‖ * ‖z‖)
      (isClosed_le (by fun_prop) (by fun_prop))
    intro u
    rw [hb]
    exact bound hs he w u
  rw [lift,LinearMap.extendOfNorm_eq hd ⟨1,hc⟩,hb]

theorem atoms (hd : DenseRange (combine v)) (hs : ∀ i j, k i j = k j i)
    (he : ∀ x, 0 ≤ form k x x ∧ form k x x ≤ ‖combine v x‖^2) (i j : ι) :
    lift v k (v i) (v j) = k i j := by
  simpa only [unit,form,linearCombination_single,one_smul] using
    agrees hd hs he (single i 1) (single j 1)

theorem order (hd : DenseRange (combine v)) (hs : ∀ i j, k i j = k j i)
    (he : ∀ x, 0 ≤ form k x x ∧ form k x x ≤ ‖combine v x‖^2)
    (u : E) : 0 ≤ lift v k u u ∧ lift v k u u ≤ ‖u‖^2 := by
  have hc : Continuous (fun x => lift v k x x) := by fun_prop
  refine hd.induction_on u (p := fun z => 0 ≤ lift v k z z ∧ lift v k z z ≤ ‖z‖^2)
    ((isClosed_le continuous_const hc).inter (isClosed_le hc (by fun_prop))) ?_
  intro x
  rw [agrees hd hs he]
  exact he x

theorem symmetry (hd : DenseRange (combine v)) (hs : ∀ i j, k i j = k j i)
    (he : ∀ x, 0 ≤ form k x x ∧ form k x x ≤ ‖combine v x‖^2)
    (u w : E) : lift v k u w = lift v k w u := by
  refine (hd.prodMap hd).induction_on (u,w)
    (p := fun z => lift v k z.1 z.2 = lift v k z.2 z.1)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨x,y⟩
  exact (agrees hd hs he x y).trans ((symmetric hs x y).trans (agrees hd hs he y x).symm)

theorem compare (hd : DenseRange (combine v)) (hs : ∀ i j, k i j = k j i)
    (ht : ∀ i j, m i j = m j i)
    (he : ∀ x, 0 ≤ form k x x ∧ form k x x ≤ form m x x ∧ form m x x ≤ ‖combine v x‖^2)
    (u : E) : lift v k u u ≤ lift v m u u := by
  refine hd.induction_on u (p := fun z => lift v k z z ≤ lift v m z z)
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [agrees hd hs (fun z => ⟨(he z).1,(he z).2.1.trans (he z).2.2⟩),
      agrees hd ht (fun z => ⟨(he z).1.trans (he z).2.1,(he z).2.2⟩)]
  exact (he x).2.1

#print axioms atoms
#print axioms compare
end Bridge
end Response.SATModel.Field
