module

public import Response.SATModel.Clock
public import Response.ER.Peel
@[expose] public section

/-!
# Thinning a fixed list of clauses

`thin p m f` is the expectation of `f` of the retained count under
independent p-thinning. We need marginal counts only. In particular when a
clause is assigned to a block, no independence of different block counts
is asserted.
-/

open Real Response.ER Response.SATModel
noncomputable section
namespace Response.SATGraph

def thin (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => (1-p)*thin p m f + p*thin p m (fun k => f (k+1))

namespace thin
variable {p : ℝ} {m : ℕ}

@[simp] theorem const (p : ℝ) (m : ℕ) (a : ℝ) : thin p m (fun _ => a) = a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [thin,ih]; ring

@[simp] theorem full (m : ℕ) (f : ℕ → ℝ) : thin 1 m f = f m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [thin, ih, ih]; ring

theorem lin (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    thin p m (fun k => a*f k + b*g k) = a*thin p m f + b*thin p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [thin]
    rw [ih, ih (fun k => f (k+1)) (fun k => g (k+1))]
    ring

theorem add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    thin p m (fun k => f k + g k) = thin p m f + thin p m g := by
  simpa only [one_mul] using lin p m f g 1 1

theorem scale (p : ℝ) (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    thin p m (fun k => a*f k) = a*thin p m f := by
  simpa only [zero_mul,add_zero] using lin p m f f a 0

theorem mono (hp : 0 ≤ p) (hu : p ≤ 1) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) :
    thin p m f ≤ thin p m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    simp only [thin]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (ih (fun k => h (k+1))) hp)

theorem switch {X : Type} [Fintype X] (μ : Probe.Law X) (p : ℝ) (m : ℕ)
    (f : X → ℕ → ℝ) :
    Probe.avg μ (fun x => thin p m (f x)) =
      thin p m (fun k => Probe.avg μ (fun x => f x k)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [thin,Probe.add,Probe.scale]
    rw [ih,ih (fun x k => f x (k+1))]

theorem compose (p q : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    thin p m (fun j => thin q j f) = thin (p*q) m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [thin]
    rw [lin p m (fun k => thin q k f) (fun k => thin q k (fun j => f (j+1))),
      ih,ih (fun j => f (j+1))]
    ring

theorem first (p : ℝ) (m : ℕ) : thin p m (fun k => (k:ℝ)) = m*p := by
  induction m with
  | zero => simp [thin]
  | succ m ih =>
    simp only [thin,Nat.cast_succ,thin.add,thin.const,ih]
    ring

theorem centered (p : ℝ) (m : ℕ) (r : ℝ) :
    thin p m (fun k => ((k:ℝ)-r)^2) = m*p*(1-p) + (m*p-r)^2 := by
  induction m generalizing r with
  | zero => simp [thin]
  | succ m ih =>
    rw [thin,ih,show (fun k : ℕ => ((↑(k+1):ℝ)-r)^2) =
      (fun k : ℕ => ((k:ℝ)-(r-1))^2) by funext k; rw [Nat.cast_succ]; ring, ih]
    rw [Nat.cast_succ]
    ring

theorem sq (hp : 0 ≤ p) (hu : p ≤ 1) (f : ℕ → ℝ) :
    (thin p m f)^2 ≤ thin p m (fun k => (f k)^2) := by
  induction m generalizing f with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [thin]
    apply le_trans _ (add_le_add
      (mul_le_mul_of_nonneg_left (ih f) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (ih (fun k => f (k+1))) hp))
    have h := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu))
      (sq_nonneg (thin p m f - thin p m (fun k => f (k+1))))
    linarith

theorem fixed_bound {n : ℕ} (hn : 0 < n) (hp : 0 ≤ p) (hu : p ≤ 1) (m r : ℕ) :
    thin p m (fixedMean n) ≤ fixedMean n r + √(m*p + (m*p-r)^2) := by
  let f (k : ℕ) := |(k:ℝ)-r|
  have h (k : ℕ) : fixedMean n k ≤ fixedMean n r + f k :=
    sub_le_iff_le_add'.mp ((le_abs_self _).trans (fixedMean_lipschitz hn k r))
  apply (mono (m := m) hp hu h).trans
  rw [add p m (fun _ => fixedMean n r) f, const]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  have e := sq (m := m) hp hu f
  simp only [f,sq_abs,centered] at e
  exact e.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg p)])

end thin
end Response.SATGraph
