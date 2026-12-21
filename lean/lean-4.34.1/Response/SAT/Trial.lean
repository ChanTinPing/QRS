module

public import Response.SAT.Barrier
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
noncomputable section
namespace Response.SAT.Barrier
inductive Trial (X : Type*)
  | empty
  | point (x : X)
  | mix (x y : Trial X) (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1)

namespace Trial
variable {X J : Type*}

def val : Trial X → (X → ℝ) → ℝ
  | empty, _ => 0
  | point x, f => f x
  | mix x y t _ _, f => (1-t)*x.val f + t*y.val f

theorem lin (x : Trial X) (a b : ℝ) (f g : X → ℝ) :
    x.val (fun i => a*f i + b*g i) = a*x.val f + b*x.val g := by
  induction x with
  | empty => simp [val]
  | point => rfl
  | mix x y t hl hu hx hy =>
    simp only [val,hx,hy]
    ring

theorem sub (x : Trial X) (r : ℝ) (f g : X → ℝ) :
    x.val (fun i => f i - r*g i) = x.val f - r*x.val g := by
  simpa only [one_mul,neg_mul,← sub_eq_add_neg] using lin x 1 (-r) f g

theorem zero (x : Trial X) : x.val (fun _ => 0) = 0 := by
  induction x <;> simp_all [val]

theorem low (x : Trial X) {f : X → ℝ} {a : ℝ} (ha : a ≤ 0) (hf : ∀ i, a ≤ f i) :
    a ≤ x.val f := by
  induction x with
  | empty => exact ha
  | point i => exact hf i
  | mix x y t hl hu hx hy =>
    rw [val]
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hy hl]

theorem budget (x : Trial X) {f : X → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ i, |f i| ≤ a) :
    |x.val f| ≤ a := by
  induction x with
  | empty => simpa [val] using ha
  | point i => exact hf i
  | mix x y t hl hu hx hy =>
    rw [val]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hy hl]

theorem sum (x : Trial X) {f : X → J → ℝ} {g : X → ℝ} (hf : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun j => x.val (fun i => f i j)) (x.val g) := by
  induction x with
  | empty => exact hasSum_zero
  | point i => exact hf i
  | mix x y t hl hu hx hy => exact (hx.mul_left (1-t)).add (hy.mul_left t)

def form (K : X → X → ℝ) (x y : Trial X) := x.val (fun i => y.val (K i))

theorem reverse {K : X → X → ℝ} (h : ∀ x y, K x y = K y x) (x y : Trial X) :
    form K x y = form K y x := by
  unfold form
  induction x with
  | empty => simp [val,zero]
  | point i => simp only [val]; exact congrArg y.val (funext fun j => h i j)
  | mix x z t hl hu hx hz =>
    simp only [val,hx,hz,lin]

theorem series {K : X → X → ℝ} {w : J → ℝ} {f : J → X → ℝ}
    (hs : ∀ i j, HasSum (fun n => w n*f n i*f n j) (K i j)) (x y : Trial X) :
    HasSum (fun n => w n*x.val (f n)*y.val (f n)) (form K x y) := by
  apply (x.sum (f := fun i n => w n*f n i*y.val (f n)) (g := fun i => y.val (K i))
    (fun i => ?_)).congr_fun
  · intro n
    simpa only [zero_mul,mul_zero,add_zero,mul_comm,mul_assoc,mul_left_comm] using
      (x.lin (w n*y.val (f n)) 0 (f n) (f n)).symm
  apply (y.sum (f := fun j n => w n*f n i*f n j) (hs i)).congr_fun
  intro n
  simpa only [zero_mul,add_zero] using (y.lin (w n*f n i) 0 (f n) (f n)).symm
end Trial
end Response.SAT.Barrier
