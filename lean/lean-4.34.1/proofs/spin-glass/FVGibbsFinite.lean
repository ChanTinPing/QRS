module

public import FVGibbsFiniteFields
@[expose] public section

/-!
# Detailed balance of every finite plus exterior

Only edges incident to the flipped site can change their contribution.
With the exterior field in the prior the log weight ratio is exactly
twice the spin times the distance-ordered local field.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap Real SpinChain
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {ω : Ω}
variable {L : ℕ} {j : Selection}

private def flipAt (i : Fin L) : Equiv.Perm (Spin L) :=
  let f := fun (x : Spin L) => Function.update x i (!(x i))
  have h : Function.Involutive f := by
    intro x
    funext a
    by_cases ha : a = i <;> simp [f,ha]
  ⟨f,f,h,h⟩

private theorem flip_sign (x : Spin L) (i a : Fin L) :
    sign (flipAt i x) a = if a = i then -sign x i else sign x a := by
  simp only [SpinChain.sign, dite_eq_left a.isLt, dite_eq_left i.isLt]
  change (if Function.update x i (!(x i)) a then (1:ℝ) else -1) =
    if a = i then -(if x i then 1 else -1) else if x a then 1 else -1
  by_cases h : a = i
  · subst a
    cases x i <;> simp
  · simp [h]

private theorem flip_extend (x : Spin L) (i : Fin L) (z : ℤ) :
    extend z (flipAt i x) = toggle (z + i.val) (extend z x) := by
  funext a
  by_cases ha : a = z + i.val
  · subst a
    simp [extend,toggle,flipAt,i.isLt]
  rw [toggle,Function.update_of_ne ha]
  unfold extend
  split_ifs with h h'
  · change Function.update x i (!(x i)) ⟨(a-z).toNat,h'⟩ = _
    rw [Function.update_of_ne (show (⟨(a-z).toNat,h'⟩ : Fin L) ≠ i by
      intro he
      have := congrArg Fin.val he
      simp only at this
      omega)]
  all_goals rfl

private def W (β σ : ℝ) (ω : Ω) (z : ℤ) (a b : Fin L) :=
  if a < b then coeff β σ ω (z+a.val) (z+b.val) else 0

private theorem energy_sum (β σ : ℝ) (ω : Ω) (z : ℤ) (x : Spin L) :
    β * energy false σ (project L z σ ω).1 x =
      ∑ a : Fin L, ∑ b : Fin L, W β σ ω z a b * sign x a * sign x b := by
  rw [energy, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a < b
  · have hl : z + a.val < z + b.val := by omega
    simp only [W, ite_eq_left h, coeff,min_eq_left hl.le,max_eq_right hl.le,
      show (z + a.val - (z+b.val)).natAbs = b.val-a.val by omega]
    change β * (((b.val-a.val:ℕ):ℝ)^(-σ) * ω (z+a.val,z+b.val) * sign x a * sign x b) = _
    ring
  · simp [W,h]

private theorem pair_change (w : Fin L → Fin L → ℝ) (hw : ∀ a, w a a = 0)
    (x : Spin L) (i a b : Fin L) :
    w a b * sign x a * sign x b - w a b * sign (flipAt i x) a * sign (flipAt i x) b =
      2 * sign x i * ((if b = i then w a i * sign x a else 0) +
        if a = i then w i b * sign x b else 0) := by
  rw [flip_sign,flip_sign]
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp [ha,hb,hw] <;> ring

private theorem energy_change (β σ : ℝ) (ω : Ω) (z : ℤ) (x : Spin L) (i : Fin L) :
    β * energy false σ (project L z σ ω).1 x -
      β * energy false σ (project L z σ ω).1 (flipAt i x) =
      2 * sign x i * incident β σ ω z i x := by
  let w := @W L β σ ω z
  have hw (a : Fin L) : w a a = 0 := by simp [w,W]
  rw [energy_sum,energy_sum, ← Finset.sum_sub_distrib]
  have hp (a b : Fin L) := pair_change (@W L β σ ω z) hw x i a b
  simp only [← Finset.sum_sub_distrib, hp, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b : Fin L => if a = i then W β σ ω z i b * sign x b else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [incident,Finset.sum_filter,W,ite_mul,zero_mul]

private theorem charge_change (σ : ℝ) (ω : Ω) (z : ℤ) (x : Spin L) (i : Fin L) :
    ChainBoundary.charge 1 (project L z σ ω).2 x -
      ChainBoundary.charge 1 (project L z σ ω).2 (flipAt i x) =
      2 * sign x i * (project L z σ ω).2 i := by
  rw [ChainBoundary.charge,ChainBoundary.charge,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [ChainBoundary.vec,flip_sign,Pi.one_apply,↓reduceIte]
    ring
  · intro a _ ha
    simp [ChainBoundary.vec, flip_sign, ha]

private theorem flow_ratio {p f : Spin L → ℝ} (t : ℝ) (hp : ∀ y, 0 < p y)
    {x y : Spin L} {u : ℝ} (h : p x * exp (t*f x) = p y * exp (t*f y) * exp u) :
    Covariance.law p f t x * (1 / (1 + exp u)) =
      Covariance.law p f t y * (1 / (1 + exp (-u))) := by
  have hn : 0 < Covariance.norm p f t := Covariance.norm_pos (fun a => (hp a).le)
    (Finset.sum_pos (fun a _ => hp a) Finset.univ_nonempty).ne' f t
  rw [Covariance.law,Covariance.law,Covariance.ray,Covariance.ray,h,exp_neg]
  field_simp
  ring

private theorem incident_flip (β σ : ℝ) (ω : Ω) (z : ℤ) (x : Spin L) (i : Fin L) :
    incident β σ ω z i (flipAt i x) = incident β σ ω z i x := by
  unfold incident
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [flip_sign, ite_eq_right (Finset.mem_filter.mp ha).2.ne]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [flip_sign, ite_eq_right (Finset.mem_filter.mp hb).2.ne']

private theorem detailed {z : ℤ} {i : Fin L}
    (hfield : ∀ x : Spin L, localField β σ ω (z+i.val) (extend z x) =
      incident β σ ω z i x + β * (project L z σ ω).2 i)
    (x : Spin L) :
    let d := project L z σ ω
    ChainBoundary.law β σ 1 d x * c β σ ω (z+i.val) (extend z x) =
      ChainBoundary.law β σ 1 d (flipAt i x) * c β σ ω (z+i.val) (extend z (flipAt i x)) := by
  intro d
  let u := 2 * sign x i * (incident β σ ω z i x + β * d.2 i)
  have h₁ : c β σ ω (z+i.val) (extend z x) = 1 / (1 + exp u) := by
    rw [c,spin_inside,hfield]
  have h₂ : c β σ ω (z+i.val) (extend z (flipAt i x)) = 1 / (1 + exp (-u)) := by
    rw [c,spin_inside,hfield,incident_flip,flip_sign,ite_eq_left rfl,mul_neg,neg_mul]
  rw [h₁,h₂]
  apply flow_ratio β (fun _ => exp_pos _)
  rw [← exp_add,← exp_add,← exp_add]
  apply congrArg exp
  unfold u d
  linear_combination energy_change β σ ω z x i + β * charge_change σ ω z x i

private theorem balance_at {n : ℕ} (i : Fin (size n))
    (hfield : ∀ x : Spin (size n), localField β σ ω (left j n+i.val) (extend (left j n) x) =
      incident β σ ω (left j n) i x + β * (project (size n) (left j n) σ ω).2 i) :
    Balance β σ ω (plus β σ j n ω) (left j n + i.val) := by
  intro f _
  rw [integral_plus,integral_plus]
  rw [← Equiv.sum_comp (flipAt i) (fun x =>
    mass β σ j n ω x * (f (extend (left j n) x) *
      c β σ ω (left j n + i.val) (extend (left j n) x)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : mass β σ j n ω x * c β σ ω (left j n+i.val) (extend (left j n) x) =
      mass β σ j n ω (flipAt i x) *
        c β σ ω (left j n+i.val) (extend (left j n) (flipAt i x)) := detailed hfield x
  rw [← flip_extend, mul_left_comm, mul_left_comm (mass β σ j n ω x), he]

/-- All volumes of the prescribed exhaustion satisfy single-site detailed
balance, for the same version of the distance-ordered field. -/
theorem finite_balance (hσ : 1/2 < σ) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (β : ℝ) (j : Selection) :
    ∀ᵐ ω ∂μ ν, ∀ n i, i ∈ block j n → Balance β σ ω (plus β σ j n ω) i := by
  filter_upwards [finite_fields hσ hm hv β] with ω hω
  intro n i hi
  simp only [block, Set.mem_Ico] at hi
  let k : Fin (size n) := ⟨(i-left j n).toNat,by omega⟩
  have hk : left j n + k.val = i := by dsimp [k]; omega
  rw [← hk]
  exact balance_at k (fun x => (hω _ _ k x).limsup_eq)

end
end FVGibbs
