module

public import Response.Observation.Tuple
public import Response.SATGraph.Pressure
@[expose] public section

/-!
# From a single pin experiment to every fixed request word

Queries are binary tests indexed by a socket and a tag. A tag can include
the side of the socket pool. Pinning uses all tags, not the request
word of a particular attachment. It is thus the same observation on every
branch of the entropy comparison.
-/

open scoped Classical
open Response.ER Response.ER.Pins Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {I W A : Type} [Fintype I] [Fintype W] [Fintype A] {k : ℕ}

/-- Linear, unnormalised integration over the first T prefix lengths.
The function being integrated may itself depend on the posterior. -/
def scan (μ : Probe.Law I) (x : I → Query W) (F : Probe.Law W → ℝ) :
    ℕ → Probe.Law W → ℝ
  | 0, _ => 0
  | T+1, p => F p + draw μ x (scan μ x F T) p

section
variable (μ : Probe.Law I) (x : I → Query W)
    (F G : Probe.Law W → ℝ) (T : ℕ) (p : Probe.Law W)

theorem scan_mono (h : ∀ q, F q ≤ G q) : scan μ x F T p ≤ scan μ x G T p := by
  induction T generalizing p with
  | zero => exact le_rfl
  | succ T ih =>
    rw [scan,scan]
    exact add_le_add (h p) (next_mono μ x ih p)

theorem scan_add :
    scan μ x (fun q => F q + G q) T p = scan μ x F T p + scan μ x G T p := by
  induction T generalizing p with
  | zero => simp [scan]
  | succ T ih =>
    have he : scan μ x (fun q => F q + G q) T = fun q => scan μ x F T q + scan μ x G T q :=
      funext ih
    rw [scan,he,next_add,scan,scan]
    ring

theorem scan_scale (a : ℝ) : scan μ x (fun q => a * F q) T p = a * scan μ x F T p := by
  induction T generalizing p with
  | zero => simp [scan]
  | succ T ih =>
    have he : scan μ x (fun q => a * F q) T = fun q => a * scan μ x F T q := funext ih
    have h := Observation.draw_linear μ x p a 0 (scan μ x F T)
    simp only [add_zero] at h
    rw [scan,he,← h,scan,mul_add]

theorem scan_restore (g : W → ℝ) :
    scan μ x (fun q => avg q g) T p = T * avg p g := by
  induction T generalizing p with
  | zero => simp [scan]
  | succ T ih =>
    have he : scan μ x (fun q => avg q g) T = fun q => T * avg q g := funext ih
    have h := Observation.draw_linear μ x p (T:ℝ) 0 (fun q => avg q g)
    simp only [add_zero] at h
    rw [scan,he,← h]
    simp only [draw,restore,Probe.avg_const,Nat.cast_succ]
    ring

theorem scan_const (c : ℝ) : scan μ x (fun _ => c) T p = T*c := by
  simpa only [Probe.avg_const] using scan_restore μ x T p (fun _ => c)

theorem scan_loss :
    scan μ x (fun q => Observation.loss μ q x k) T p = Observation.lengths μ x k T p := by
  induction T generalizing p with
  | zero => rfl
  | succ T ih =>
    have he : scan μ x (fun q => Observation.loss μ q x k) T =
        Observation.lengths μ x k T := funext ih
    rw [scan,he,Observation.lengths]

end

variable [Nonempty I] [Nonempty A]

theorem draws_flat (k : ℕ) (f : List I → ℝ) :
    Observation.draws (uniform I) k f =
      avg (uniform (Fin k → I)) (fun j => f (List.ofFn j)) := by
  induction k generalizing f with
  | zero => simp [Observation.draws]
  | succ k ih =>
    rw [Observation.draws,ih,uniform_cons,Probe.swap]
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

/-- We only ever pay a fixed finite tag factor, not a factor per socket. -/
theorem restrict_tags (a : Fin k → A) (f : (Fin k → I × A) → ℝ) (hf : ∀ u, 0 ≤ f u) :
    avg (uniform (Fin k → I)) (fun j => f (fun r => (j r,a r))) ≤
      (Fintype.card A:ℝ)^k * avg (uniform (Fin k → I × A)) f := by
  let d : (Fin k → I) → Fin k → I × A := fun j r => (j r,a r)
  have hi : Function.Injective d := by
    intro x y h
    exact funext fun i => congrArg Prod.fst (congrFun h i)
  have hs : (∑ j, f (d j)) ≤ ∑ u, f u := by
    rw [← Finset.sum_image hi.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg hf
  have hI : (Fintype.card I:ℝ) ≠ 0 := by positivity
  have hA : (Fintype.card A:ℝ) ≠ 0 := by positivity
  simp only [Probe.avg,uniform,← Finset.mul_sum,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) k))).trans
  rw [mul_pow]
  exact le_of_eq (by field_simp)

def wordGap (x : I × A → Query W) (a : Fin k → A) (q : Probe.Law W) :=
  avg (uniform (Fin k → I)) fun j =>
    |avg q (fun w => ∏ r, (x (j r,a r)).bit w) - ∏ r, prob q (x (j r,a r))|

theorem wordGap_le (x : I × A → Query W) (a : Fin k → A) (q : Probe.Law W) :
    wordGap x a q ≤
      (Fintype.card A:ℝ)^k * Observation.loss (uniform (I × A)) q x k := by
  unfold Observation.loss
  rw [draws_flat]
  have h := restrict_tags a (fun j => Observation.defect q x (List.ofFn j))
    (fun j => abs_nonneg _)
  simpa only [wordGap,Observation.defect,Observation.bundle,Pins.prob,List.map_ofFn,
    List.prod_ofFn,Function.comp_apply] using h

/-- A single, word-independent pin experiment simultaneously has this
price for each request word. The posterior error is averaged over pins. -/
theorem tagged_pins (x : I × A → Query W) (a : Fin k → A)
    (T : ℕ) (p : Probe.Law W) (ε : ℝ) (he : 0 ≤ ε) :
    4*ε^3 * scan (uniform (I × A)) x (wordGap x a) T p ≤
      (Fintype.card A:ℝ)^k * (k:ℝ) * (1 + 3*T*ε^4) := by
  let μ := uniform (I × A)
  have h := scan_mono μ x _ _ T p (wordGap_le x a)
  rw [scan_scale,scan_loss] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*ε^3)).trans
  rw [mul_left_comm,mul_assoc ((Fintype.card A:ℝ)^k) (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (Observation.tuple_pins μ x k T p ε he) (by positivity)

end Response.SATGraph
