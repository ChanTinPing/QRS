module

public import Response.SATModel.WeakStep
@[expose] public section

/-!
# Lifting a finite test to the diagonal moment metric

No approximation in full operator norm: split β W into two nonnegative
diagonals. The mass on the explicit one is paid by the finite compression;
on the other, passivity suffices. A single positive square joins the two.
-/
noncomputable section
namespace Response.SATModel.Field
open Real
open scoped RealInnerProductSpace

structure Weight where
  coeff : ℕ → ℝ
  nn : ∀ i, 0 ≤ coeff i
  bdd : ∃ c : ℝ, ∀ i, coeff i ≤ c

instance : CoeFun Weight (fun _ => ℕ → ℝ) := ⟨Weight.coeff⟩

def Weight.mul (w : Weight) (x : Space) : Space :=
  ⟨fun i => w i * x i, by
    obtain ⟨c,hc⟩ := w.bdd
    refine ((lp.memℓp x).norm.const_mul c).mono ?_
    intro i
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (w.nn _)]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)⟩

namespace Weight
variable (w : Weight)

@[simp] theorem mul_apply (x : Space) (i : ℕ) : w.mul x i = w i * x i := rfl

@[simp] theorem coord_mul (x : Space) (i : ℕ) : coord (w.mul x) i = w i * coord x i := by
  simp [coord,mul_assoc]

@[simp] theorem mul_add (x y : Space) : w.mul (x+y) = w.mul x + w.mul y := by
  apply lp.ext
  funext i
  simp [_root_.mul_add]

@[simp] theorem mul_sub (x y : Space) : w.mul (x-y) = w.mul x - w.mul y := by
  apply lp.ext
  funext i
  simp [_root_.mul_sub]

def root : Weight :=
  ⟨fun i => √(w i),fun _ => Real.sqrt_nonneg _,by
    obtain ⟨c,hc⟩ := w.bdd
    exact ⟨√c, fun i => Real.sqrt_le_sqrt (hc i)⟩⟩

def size (x : Space) : ℝ := ‖w.root.mul x‖
theorem size_nonneg (x : Space) : 0 ≤ w.size x := norm_nonneg _

theorem size_sq (x : Space) : w.size x ^ 2 = ⟪x,w.mul x⟫ := by
  rw [size,← real_inner_self_eq_norm_sq]
  refine (coord_inner _ _).unique ((coord_inner _ _).congr_fun (fun i => ?_))
  simp only [coord_mul,root]
  congr 1
  linear_combination (coord x i)^2 * Real.sq_sqrt (w.nn i)

theorem size_add (x y : Space) : w.size (x+y) ≤ w.size x + w.size y := by
  simp only [size,mul_add]
  exact norm_add_le _ _

theorem size_sub (x y : Space) : w.size (x-y) = w.size (y-x) := by
  simp only [size,mul_sub]
  exact norm_sub_rev _ _

theorem size_sum (x : Space) :
    HasSum (fun n => w n * (x n)^2) (w.size x ^ 2) := by
  rw [size_sq]
  refine (lp.hasSum_inner (𝕜 := ℝ) x (w.mul x)).congr_fun (fun i => ?_)
  rw [Real.inner_apply,mul_apply]
  ring

theorem size_low {a : ℝ} (h : ∀ i, a ≤ w i) (x : Space) : a * ‖x‖^2 ≤ w.size x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le (fun i => ?_) ((lp.hasSum_inner (𝕜 := ℝ) x x).mul_left a) (w.size_sum x)
  simpa only [Real.inner_apply,sq] using mul_le_mul_of_nonneg_right (h i) (sq_nonneg (x i))

theorem size_high {a : ℝ} (h : ∀ i, w i ≤ a) (x : Space) : w.size x ^ 2 ≤ a * ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le (fun i => ?_) (w.size_sum x) ((lp.hasSum_inner (𝕜 := ℝ) x x).mul_left a)
  simpa only [Real.inner_apply,sq] using mul_le_mul_of_nonneg_right (h i) (sq_nonneg (x i))

theorem mul_cost {a : ℝ} (ha : ∀ i, w i ≤ a) (x : Space) :
    ‖w.mul x‖ ^ 2 ≤ a * w.size x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le (fun i => ?_) (lp.hasSum_inner (𝕜 := ℝ) (w.mul x) (w.mul x))
    ((w.size_sum x).mul_left a)
  rw [Real.inner_apply,mul_apply]
  have := mul_le_mul_of_nonneg_right (ha i) (mul_nonneg (w.nn i) (sq_nonneg (x i)))
  linarith

end Weight

/-- Quadratic test in the original diagonal coordinates, without inverses
of any weights (in particular a weight is allowed to be zero). -/
def Paid (K : Form) (w : Weight) (ρ : ℝ) : Prop :=
  ∀ x, K (w.mul x) (w.mul x) ≤ ρ * w.size x ^ 2

theorem Passive.paid {K : Form} (hk : Passive K) (w : Weight) {τ : ℝ}
    (ht : ∀ i, w i ≤ τ) : Paid K w τ := by
  intro x
  exact (hk.cap _).trans (w.mul_cost ht x)

theorem Passive.merge {K : Form} (hk : Passive K) {u v w : Weight}
    {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ i, u i + v i = β * w i)
    (hu : Paid K u a) (hv : Paid K v b) (x : Space) :
    β * K (w.mul x) (w.mul x) ≤ (a+b) * w.size x ^ 2 := by
  have hw : u.mul x + v.mul x = β • w.mul x := by
    apply lp.ext
    funext i
    simp only [FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
      Weight.mul_apply,← add_mul,hs,mul_assoc]
  have hcost : u.size x^2 + v.size x^2 = β * w.size x ^ 2 := by
    rw [u.size_sq,v.size_sq,w.size_sq,← inner_add_right,hw,real_inner_smul_right]
  have hpos := hk.pos (b • u.mul x - a • v.mul x)
  have hsc : K (u.mul x + v.mul x) (u.mul x + v.mul x) =
      β^2 * K (w.mul x) (w.mul x) := by
    simp only [hw,map_smul,_root_.smul_apply,smul_eq_mul,sq,mul_assoc]
  simp only [map_sub,map_add,map_smul,_root_.add_apply,_root_.sub_apply,
    _root_.smul_apply,smul_eq_mul] at hpos hsc
  apply le_of_mul_le_mul_left _ (show 0 < a*b*β by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (hu x) (show 0 ≤ b*(a+b) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hv x) (show 0 ≤ a*(a+b) by positivity)
  linear_combination h₁ + h₂ + hpos - a*b*hsc + a*b*(a+b)*hcost

/-- The finite lift. The untested diagonal `V` is only bounded in height. -/
theorem Passive.diagonal {K : Form} (hk : Passive K) {u v w : Weight}
    {β ρ τ : ℝ} (hβ : 0 < β) (ht : 0 < τ) (hg : τ < ρ)
    (hs : ∀ i, u i + v i = β * w i) (htail : ∀ i, v i ≤ τ)
    (hu : Paid K u (ρ - τ)) (x : Space) :
    β * K (w.mul x) (w.mul x) ≤ ρ * w.size x ^ 2 := by
  simpa only [sub_add_cancel] using hk.merge hβ (sub_pos.mpr hg) ht hs hu (hk.paid v htail) x

#print axioms Passive.diagonal
end Response.SATModel.Field
