module

public import Response.Regular.Entropy
public import Response.Regular.Kernel
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B]

def massForm (J : B → B → ℝ) (r : B → ℝ) :=
  ∑ a, ∑ b, J a b * (r a * r b)

theorem linear_cancel {J : B → B → ℝ} (sym : ∀ a b, J a b = J b a)
    {r μ : B → ℝ} (hr : ∑ a, r a = 1) (hm : ∑ a, μ a = 1)
    (unit : ∀ a, ∑ b, J a b * μ b = 1) :
    massForm J r - 1 = massForm J (fun a => r a - μ a) := by
  have lin (u : B → ℝ) : (∑ a, ∑ b, J a b * (u a * μ b)) = ∑ a, u a := by
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [mul_left_comm (J a _) (u a)]
    rw [← Finset.mul_sum,unit,mul_one]
  have rev : (∑ a, ∑ b, J a b * (μ a * r b)) = 1 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, ∑ a, J b a * (r b * μ a) := by
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
          rw [sym a b, mul_comm (μ a)]
      _ = _ := (lin r).trans hr
  unfold massForm
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [lin,lin,rev,hr,hm]
  ring

variable {C : Type*} [Fintype C] [DecidableEq C]

abbrev Labels (C : Type*) := Option C × Option C
def tensor (q p : ℝ) (a b : Labels C) := kernel q p a.1 b.1 * kernel q p a.2 b.2

omit [Fintype C] in
theorem tensor_sym (q p : ℝ) (a b : Labels C) : tensor q p a b = tensor q p b a := by
  have sym (i j : Option C) : kernel q p i j = kernel q p j i := by
    cases i <;> cases j <;> simp [kernel, eq_comm]
  exact congrArg₂ (· * ·) (sym _ _) (sym _ _)

theorem mass_energy (q p : ℝ) (r : Labels C → ℝ) :
    massForm (tensor q p) r = energy (kernel q p) (fun i j => r (i,j)) := by
  unfold massForm energy pairing
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [tensor,mul_assoc]

/-- Actual excess of the weighted row masses. No term for soft rows and
no error independent of the divergence appear in this bound. -/
theorem excess_le {q p L T : ℝ} {μ r : Labels C → ℝ}
    (hp : 1-p ≠ 0) (hq : 0 ≤ q) (hs : p^2 * Fintype.card C ≤ 1)
    (hr : ∑ a, r a = 1) (hm : ∑ a, μ a = 1)
    (unit : ∀ a, ∑ b, tensor q p a b * μ b = 1)
    (rows : ∀ i, (∑ j, r (i,j)) = ∑ j, μ (i,j))
    (cols : ∀ j, (∑ i, r (i,j)) = ∑ i, μ (i,j))
    (pos : ∀ a, 0 ≤ r a) (ref : ∀ a, 0 < μ a)
    (hL : 2 ≤ L) (ht : 0 ≤ T)
    (small : ∀ i j, μ (some i,some j) ≤ T)
    (gap : ∀ i j, L ≤ log (T / μ (some i,some j)))
    (cap : ∀ i j, r (some i,some j) ≤ L*T) :
    massForm (tensor q p) r - 1 ≤
      (q/(1-p)^2)^2 * (4*T * ∑ a, cost (r a) (μ a)) := by
  rw [linear_cancel (tensor_sym q p) hr hm unit, mass_energy]
  refine (energy_upper (by intro i; rw [Finset.sum_sub_distrib, rows, sub_self])
    (by intro j; rw [Finset.sum_sub_distrib, cols, sub_self]) hp hq hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.sum_comm]
  have nn (a : Labels C) := cost_nonneg (pos a) (ref a)
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => nn (none,j))) (by positivity : 0 ≤ 4*T))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_option]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn (some i,none)))
    (by positivity : 0 ≤ 4*T))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    cost_bound (pos _) (ref _) (small i j) hL (gap i j) (cap i j)

end Response.Regular
