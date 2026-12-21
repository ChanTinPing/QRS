module

public import Response.SATGraph.CrossEntropy
@[expose] public section

/-!
# Global pins, local prediction budgets

The observer samples the global law μ, but its progress is measured by
the mean squared predictions only on a designated family of interest.
A family covered with density ratio D costs at most D in *fourth power*
over the whole pin prefix. This does not require revealing which global
queries happen to belong to that family.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {I J W A : Type} [Fintype I] [Fintype J] [Fintype W]
  {μ : Probe.Law J} {ν : Probe.Law I} {x : I → Query W} {y : J → Query W}
  {D : ℝ}

/-- Domination of a family of tests, not of an entire product experiment. -/
structure Covers (μ : Probe.Law J) (y : J → Query W) (ν : Probe.Law I) (x : I → Query W)
    (D : ℝ) : Prop where
  nn : 0 ≤ D
  le : ∀ g : Query W → ℝ, (∀ f, 0 ≤ g f) →
    avg ν (fun i => g (x i)) ≤ D * avg μ (fun j => g (y j))

omit [Fintype W] in
theorem covers_uniform [Nonempty I] [Nonempty J] (e : I ↪ J) (h : ∀ i, y (e i) = x i) :
    Covers (uniform J) y (uniform I) x ((Fintype.card J:ℝ)/Fintype.card I) := by
  refine ⟨by positivity,?_⟩
  intro g hg
  have hu : ∑ i, g (x i) ≤ ∑ j, g (y j) := by
    simp_rw [← h]
    rw [← Finset.sum_image (f := fun j => g (y j)) e.injective.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j => hg _)
  simp only [avg,uniform,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
  have hI : (Fintype.card I:ℝ) ≠ 0 := by positivity
  have hJ : (Fintype.card J:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

theorem Covers.progress (h : Covers μ y ν x D) (p : Probe.Law W) :
    cost ν x p + D * energy ν x p ≤ draw μ y (fun q => D * energy ν x q) p := by
  let edge (f : Query W) := avg ν (fun i => cov p f (x i) ^ 2)
  have hcost : cost ν x p ≤ D * avg μ (fun j => edge (y j)) :=
    h.le edge (fun f => Probe.nonneg _ fun _ => sq_nonneg _)
  have h₁ (j : J) : edge (y j) + energy ν x p ≤ observe p (y j) (energy ν x) := by
    unfold edge energy observe
    rw [← Probe.add,← Probe.scale,← Probe.scale,← Probe.add]
    apply Probe.mono
    exact fun i => le_sub_iff_add_le.mp (gain p (y j) (x i))
  have h₂ := Probe.mono μ h₁
  rw [Probe.add,avg_const] at h₂
  have h₃ := Observation.draw_linear μ y p D 0 (energy ν x)
  simp only [add_zero] at h₃
  rw [← h₃]
  exact (add_le_add hcost le_rfl).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₂ h.nn)

theorem Covers.budget (h : Covers μ y ν x D) (T : ℕ) (p : Probe.Law W) :
    scan μ y (cost ν x) T p ≤ D := by
  suffices h₀ : scan μ y (cost ν x) T p + D * energy ν x p ≤ D by
    have h₁ : 0 ≤ energy ν x p := Probe.nonneg _ fun _ => sq_nonneg _
    exact (le_add_of_nonneg_right (mul_nonneg h.nn h₁)).trans h₀
  induction T generalizing p with
  | zero =>
    rw [scan,zero_add]
    apply mul_le_of_le_one_right h.nn
    apply le_trans _ (avg_const ν 1).le
    exact Probe.mono _ fun i => pow_le_one₀ (Pins.mem p (x i)).1 (Pins.mem p (x i)).2
  | succ T ih =>
    have h₁ := next_mono μ y (G := fun _ => D) ih p
    rw [next_add] at h₁
    have he := Observation.draw_linear μ y p 0 D (energy ν x)
    simp only [zero_mul,zero_add] at he
    rw [← he] at h₁
    rw [scan]
    linarith [h.progress p]

theorem Covers.local_probe (h : Covers μ y ν x D) (T : ℕ) (p : Probe.Law W)
    (g : Probe.Law W → Query W) {ε : ℝ} (hε : 0 ≤ ε) :
    4*ε^3 * scan μ y (fun t => avg ν fun i => |cov t (x i) (g t)|) T p ≤
      D + 3*T*ε^4 := by
  have h₀ (t : Probe.Law W) :
      4*ε^3 * avg ν (fun i => |cov t (x i) (g t)|) ≤ cost ν x t + 3*ε^4 := by
    let z := avg ν (fun i => |cov t (x i) (g t)|)
    have h₁ : z^4 ≤ cost ν x t := Observation.decorrelate ν t x (g t)
    have hz : 0 ≤ z := Probe.nonneg _ fun _ => abs_nonneg _
    change 4*ε^3*z ≤ _
    have ht : 0 ≤ (z-ε)^2*(z^2 + 2*z*ε + 3*ε^2) := by positivity
    linarith
  have h₁ := scan_mono μ y _ _ T p h₀
  rw [scan_scale,scan_add,scan_const] at h₁
  linarith [h.budget T p]

section

variable [Nonempty I] {z : I × A → Query W} {k : ℕ}

theorem wordGap_tagged (z : I × A → Query W) (a : Fin k → A) (t : Probe.Law W) :
    wordGap z a t = avg (uniform (Fin k → I)) (fun j =>
      Observation.defect t z (List.ofFn fun i => (j i,a i))) := by
  simp only [wordGap,Observation.defect,prob,Observation.bundle,List.map_ofFn,
    List.prod_ofFn,Function.comp_apply]

private theorem word_peel (z : I × A → Query W) (a : Fin k → A) (b : A) (t : Probe.Law W) :
    wordGap z (Fin.cons b a) t ≤ wordGap z a t +
      avg (uniform (Fin k → I)) fun j => avg (uniform I) fun i =>
        |cov t (z (i,b)) (Observation.bundle z (List.ofFn fun r => (j r,a r)))| := by
  rw [wordGap_tagged,uniform_cons,Probe.swap,wordGap_tagged,← Probe.add]
  apply Probe.mono
  intro j
  rw [add_comm (_:ℝ)]
  have h := Probe.mono (uniform I) (fun i =>
    Observation.factor t z (List.ofFn fun r => (j r,a r)) (i,b))
  rw [Probe.add,avg_const] at h
  simpa only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ] using h

/-- Arbitrary prescribed tag word. The cost does not contain a factor
exponential in the word length or in the number of tags. -/
theorem covered_word (h : ∀ b, Covers μ y (uniform I) (fun i => z (i,b)) D)
    (a : Fin k → A) (T : ℕ) (p : Probe.Law W) {ε : ℝ} (hε : 0 ≤ ε) :
    4*ε^3 * scan μ y (wordGap z a) T p ≤ (k:ℝ) * (D + 3*T*ε^4) := by
  induction k with
  | zero =>
    have he : wordGap z a = fun _ => 0 := by funext t; simp [wordGap]
    rw [he,scan_const]; simp
  | succ k ih =>
    let b := a 0
    let l (i : Fin k) := a i.succ
    have ha : a = Fin.cons b l := by
      funext i
      cases i using Fin.cases <;> simp [b,l]
    rw [ha]
    have hb := scan_mono μ y _ _ T p (word_peel z l b)
    rw [scan_add,scan_avg] at hb
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*ε^3)).trans
    rw [mul_add, Nat.cast_succ, add_mul (k:ℝ) 1, one_mul]
    apply add_le_add (ih l)
    rw [← Probe.scale]
    apply le_trans _ (avg_const (uniform (Fin k → I)) _).le
    exact Probe.mono _ fun j => (h b).local_probe T p
      (fun _ => Observation.bundle z (List.ofFn fun r => (j r,l r))) hε

end
end Response.SATGraph
