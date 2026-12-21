module

public import SATDotRayAtom
@[expose] public section

/-! One triangle of moments for the entire core of the finite surrogate.
No sign requirement is used in the expansion; the negative branch uses
its own one-dimensional signed difference. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom
open Finset

theorem inner_left {u v c : ℝ} {A : ℕ → ℕ → ℝ} (ha : Series (inner v) u v c A)
    (s : ℕ) : A s 0 = u^s := by
  induction s with
  | zero => simp [ha.init,inner]
  | succ s ih => rw [ha.edge,ih,pow_succ']

theorem inner_second {u v c : ℝ} {A : ℕ → ℕ → ℝ} (ha : Series (inner v) u v c A)
    (s : ℕ) : A (s+1) 1 = ((s:ℝ)+1)*(c+u*v)*u^s - v*u^(s+1) := by
  induction s with
  | zero =>
    rw [ha.step 0 0,ha.init,ha.init,inner_left ha]
    simp only [inner,ite_true,pow_zero]
    ring
  | succ s ih =>
    rw [ha.step (s+1) 0,inner_left ha,inner_left ha,ih]
    push_cast
    ring

theorem inner_bulk {u v c : ℝ} {A : ℕ → ℕ → ℝ} (ha : Series (inner v) u v c A)
    (s r : ℕ) : A (s+2) (r+2) =
      ∑ h∈range (s+1), bin u (s+2) (h+2) * (c+u*v)^(h+2) * bin v r h := by
  rw [series_unique ha (inner_series u v c)]
  unfold coeff expand
  rw [sum_range_succ' _ (s+2),sum_range_succ' _ (s+1)]
  simp only [inner,mul_zero,add_zero]

variable {I : Type} [Fintype I]

def moment (w u v d : I → ℝ) (i j k : ℕ) :=
  ∑ a, w a * u a ^ i * v a ^ j * d a ^ k

def base (w v : I → ℝ) (k : ℕ) := ∑ a, w a * v a ^ k

theorem positive_step (w u v : I → ℝ) (i j k : ℕ) :
    let M := moment w u v (fun a => (1-u a)*(1-v a))
    M i j (k+1) = M i j k - M i (j+1) k - M (i+1) j k + M (i+1) (j+1) k := by
  simp only [moment,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [pow_succ,pow_succ,pow_succ]
  ring

def minus (w v : I → ℝ) (n k : ℕ) := ∑ a, w a * v a ^ n * (v a - 1) ^ k

theorem negative_step (w v : I → ℝ) (i k : ℕ) :
    minus w v i (k+1) = minus w v (i+1) k - minus w v i k := by
  simp only [minus,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [pow_succ,pow_succ]
  ring

theorem negative_read (w v : I → ℝ) (i j k : ℕ) :
    moment w v v (fun a => -v a + v a*v a) i j k = minus w v (i+j+k) k := by
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [show -v a + v a*v a = v a*(v a-1) by ring,mul_pow,pow_add,pow_add]
  ring

def kernelRead (M : ℕ → ℕ → ℕ → ℝ) (s t r l : ℕ) :=
  ∑ h∈range (s+1), ∑ j∈range (t+1),
    (((s+2).choose (h+2) : ℝ) * r.choose h * t.choose j * l.choose j) *
      M (s-h+(t-j)) (r-h+(l-j)) (h+2+j)

theorem aggregate (w u v c : I → ℝ) {A B : I → ℕ → ℕ → ℝ}
    (ha : ∀ a, Series (inner (v a)) (u a) (v a) (c a) (A a))
    (hb : ∀ a, Series (bin (v a)) (u a) (v a) (c a) (B a))
    (s t r l : ℕ) :
    (∑ a, w a * A a (s+2) (r+2) * B a t l) =
      kernelRead (moment w u v (fun a => c a+u a*v a)) s t r l := by
  unfold kernelRead moment
  simp only [mul_sum]
  rw [show (∑ a, w a * A a (s+2) (r+2) * B a t l) =
      ∑ a, ∑ h∈range (s+1), ∑ j∈range (t+1),
        (((s+2).choose (h+2) : ℝ) * r.choose h * t.choose j * l.choose j) *
          (w a * u a^(s-h+(t-j)) * v a^(r-h+(l-j)) * (c a+u a*v a)^(h+2+j)) from ?_]
  · rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [inner_bulk (ha a),series_unique (hb a) (outer_series (u a) (v a) (c a))]
  unfold coeff expand
  rw [mul_sum _ _ (w a),sum_mul]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [bin,Nat.add_sub_add_right,pow_add]
  ring

#print axioms aggregate
#print axioms positive_step
#print axioms negative_read
#print axioms negative_step
#print axioms inner_second

end Response.SATSign.Middle.NorthFinite.Atom

