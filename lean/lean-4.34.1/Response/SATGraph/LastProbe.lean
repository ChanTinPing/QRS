module

public import Response.SATGraph.CrossEntropy
@[expose] public section

/-!
# A final probe after observing the full attachment

The change in the posterior is integrated against the law of the actual
observed attachment. Bayes' formula then contains no inverse likelihood.
Even the zero-probability branches are covered by the identities below.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {J W U I A : Type} [Fintype J] [Fintype W] [Fintype U] [Fintype I] [Fintype A]

section
variable (q : Probe.Law W) (K : W → Probe.Law J) (f : Query W)

def report (K : W → Probe.Law J) (j : J) : Query W where
  bit w := (K w).w j
  nn w := (K w).nonneg j
  le w := (single_le_sum (fun i _ => (K w).nonneg i) (mem_univ j)).trans_eq (K w).total

def drift (q : Probe.Law W) (K : W → Probe.Law J) (f : Query W) :=
  avg (mix q K) (fun j => |prob (after q (report K j)) f - prob q f|)

def centred (q : Probe.Law W) (f : Query W) (u : W → ℝ) :=
  avg q (fun w => (f.bit w - prob q f) * u w)

theorem centred_eq (u : W → ℝ) :
    centred q f u = avg q (fun w => f.bit w * u w) - prob q f * avg q u := by
  simp only [centred, sub_mul,avg_sub,Probe.scale]

theorem drift_eq [Nonempty J] :
    drift q K f = avg (uniform J)
      (fun j => |centred q f (fun w => likelihood (K w) (uniform J) j)|) := by
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← abs_of_nonneg ((mix q K).nonneg j),← abs_mul,
      ← abs_of_nonneg ((uniform J).nonneg j),← abs_mul]
  congr 1
  have hx : (mix q K).w j = prob q (report K j) := rfl
  rw [mul_sub,hx]
  change prob q (report K j) * avg (after q (report K j)) f.bit -
    prob q (report K j) * prob q f = _
  rw [bayes,centred_eq,mul_sub,← Probe.scale,mul_left_comm,← Probe.scale]
  have ht (w : W) : (uniform J).w j * likelihood (K w) (uniform J) j = (report K j).bit w := by
    unfold likelihood
    rw [mul_div_cancel₀ _ (show (uniform J).w j ≠ 0 by simp [uniform])]
    rfl
  simp only [mul_left_comm ((uniform J).w j) (f.bit _),ht]
  unfold prob
  simp only [mul_comm (f.bit _),mul_comm (avg q (report K j).bit)]

theorem drift_mixture [Nonempty J] (ν : Probe.Law U) (R : U → W → Probe.Law J) :
    drift q (fun w => mix ν (fun u => R u w)) f ≤ avg ν (fun u => drift q (R u) f) := by
  simp only [drift_eq,likelihood_mix,centred,← Probe.scale]
  rw [Probe.swap ν (uniform J)]
  apply Probe.mono; intro j
  rw [Probe.swap q ν]
  exact abs_avg _ _

theorem centred_approx (R P : W → ℝ) (c : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    |centred q f R| ≤ avg q (fun w => |R w - B*P w|) +
      B * (|avg q (fun w => f.bit w * P w) - prob q f*c| + |avg q P - c|) := by
  let L (w : W) := R w - B * P w
  have h₁ : |centred q f L| ≤ avg q (fun w => |R w - B*P w|) := by
    apply (abs_avg _ _).trans
    apply Probe.mono; intro w
    rw [abs_mul]
    have hb := Pins.mem q f
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [f.nn w], by linarith [f.le w]⟩)
  have h₂ : |centred q f P| ≤ |avg q (fun w => f.bit w * P w) - prob q f*c| +
      |avg q P - c| := by
    rw [centred_eq]
    apply (abs_sub_le _ (prob q f*c) _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (Pins.mem q f).1,abs_sub_comm c]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (Pins.mem q f).2)
  have he : centred q f R = centred q f L + B * centred q f P := by
    unfold centred
    rw [← Probe.scale,← Probe.add]
    apply congrArg (avg q); funext w; unfold L; ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hB]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hB)

end
section
variable {k : ℕ} [Nonempty I] (x : I × A → Query W) (a : Fin k → A) (b : A)
    (q : Probe.Law W)

omit [Fintype A] in
theorem wordGap_cons :
    wordGap x (Fin.cons b a) q = avg (uniform I) (fun i => avg (uniform (Fin k → I)) (fun j =>
      |avg q (fun w => (x (i,b)).bit w * incoming x a w j) -
        prob q (x (i,b)) * ∏ r, prob q (x (j r,a r))|)) := by
  unfold wordGap
  rw [uniform_cons]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,incoming]

variable (legal : (Fin k → I) → Prop) (p : A → ℝ) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (K : W → Probe.Law (Fin k → I))
    (hK : ∀ w, Reweights (uniform (Fin k → I)) (K w) (offer x a legal w).bit)
    (hlegal : ∀ j, Function.Injective j → legal j)

omit [Fintype A] in
include hp hK hlegal in
theorem drift_offer :
    avg (uniform I) (fun i => drift q K (x (i,b))) ≤
      normalizer p a * (avg q (shortfall x p a) + 2*((k:ℝ)^2 / Fintype.card I) +
        (wordGap x (Fin.cons b a) q + wordGap x a q)) := by
  have hB := normalizer_pos a p hp
  let U := uniform (Fin k → I)
  let err (j : Fin k → I) (w : W) :=
    |likelihood (K w) U j - normalizer p a * incoming x a w j|
  have h₁ : avg U (fun j => avg q (err j)) ≤
      normalizer p a * (avg q (shortfall x p a) + 2*((k:ℝ)^2 / Fintype.card I)) := by
    rw [Probe.swap]
    have h := Probe.mono q (offer_error x a legal p hp K hK hlegal)
    rwa [Probe.scale,Probe.add,avg_const] at h
  have h₂ (i : I) : drift q K (x (i,b)) ≤
      avg U (fun j => avg q (err j)) + normalizer p a *
        (avg U (fun j => |avg q (fun w => (x (i,b)).bit w * incoming x a w j) -
          prob q (x (i,b)) * ∏ r, prob q (x (j r,a r))|) + wordGap x a q) := by
    rw [drift_eq]
    unfold wordGap
    change _ ≤ _ + _ * (_ + avg U _)
    rw [← Probe.add,← Probe.scale,← Probe.add]
    exact Probe.mono U fun j => centred_approx q (x (i,b))
      (fun w => likelihood (K w) U j) (fun w => incoming x a w j)
      (∏ r, prob q (x (j r,a r))) hB.le
  apply (Probe.mono _ h₂).trans
  rw [Probe.add,avg_const,Probe.scale,Probe.add,avg_const,wordGap_cons,
    mul_add (normalizer p a) (_+_) (_+_)]
  exact add_le_add h₁ le_rfl

variable [Nonempty A]
include hp hK hlegal in
theorem pinned_drift (T : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    4*ε^3 * scan (uniform (I × A)) x
      (fun t => avg (uniform I) (fun i => drift t K (x (i,b)))) T q ≤
      normalizer p a * (4*ε^3*T * (avg q (shortfall x p a) + 2*((k:ℝ)^2 / Fintype.card I)) +
        ((Fintype.card A:ℝ)^(k+1) * (k+1:ℕ) * (1 + 3*T*ε^4) +
        (Fintype.card A:ℝ)^k * k * (1 + 3*T*ε^4))) := by
  let μ := uniform (I × A)
  have h := scan_mono μ x _ _ T q (fun t => drift_offer x a b t legal p hp K hK hlegal)
  rw [scan_scale,scan_add,scan_add,scan_restore,scan_const,scan_add] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*ε^3)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (normalizer_pos a p hp).le
  rw [mul_add,mul_add (4*ε^3) (scan _ _ _ _ _) _]
  apply add_le_add _ (add_le_add (tagged_pins x (Fin.cons b a) T q ε hε)
    (tagged_pins x a T q ε hε))
  exact le_of_eq (by ring)

include hp in
/-- Even the new word need not be observed. Not revealing it can only
reduce the mean absolute change in a posterior probe. -/
theorem pinned_block_drift (ν : Probe.Law U) (words : U → Fin k → A)
    (ok : U → (Fin k → I) → Prop) (hok : ∀ u j, Function.Injective j → ok u j)
    (R : U → W → Probe.Law (Fin k → I))
    (hR : ∀ u w, Reweights (uniform _) (R u w) (offer x (words u) (ok u) w).bit)
    (T : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    4*ε^3 * scan (uniform (I × A)) x
      (fun t => avg (uniform I)
        (fun i => drift t (fun w => mix ν (fun u => R u w)) (x (i,b)))) T q ≤
      avg ν (fun u => normalizer p (words u) *
        (4*ε^3*T * (avg q (shortfall x p (words u)) + 2*((k:ℝ)^2 / Fintype.card I)) +
        ((Fintype.card A:ℝ)^(k+1) * (k+1:ℕ) * (1 + 3*T*ε^4) +
        (Fintype.card A:ℝ)^k * k * (1 + 3*T*ε^4)))) := by
  let μ := uniform (I × A)
  have h (t : Probe.Law W) :
      avg (uniform I) (fun i => drift t (fun w => mix ν (fun u => R u w)) (x (i,b))) ≤
      avg ν (fun u => avg (uniform I) (fun i => drift t (R u) (x (i,b)))) := by
    rw [Probe.swap ν (uniform I)]
    exact Probe.mono _ fun i => drift_mixture t (x (i,b)) ν R
  apply (mul_le_mul_of_nonneg_left (scan_mono μ x _ _ T q h)
    (by positivity : 0 ≤ 4*ε^3)).trans
  rw [scan_avg,← Probe.scale]
  exact Probe.mono _ fun u => pinned_drift x (words u) b q (ok u) p hp (R u) (hR u) (hok u) T ε hε

end

end Response.SATGraph
