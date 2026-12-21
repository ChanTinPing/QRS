module

public import Response.SATGraph.IndexedHoles
public import Response.SATGraph.Transcript
@[expose] public section

/-!
# One physical packet and its predicted information cost

The empirical posterior is taken at a fixed visible base. The new word
is sampled independently of the hidden base. It is averaged inside
the likelihood; the charged statistic is the entire mixed output.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W A I S U J X : Type} [Fintype W] [Fintype U] [Fintype J] [Fintype X]

theorem mix_swap (p : Probe.Law W) (q : Probe.Law U) (L : U → W → Probe.Law X) :
    mix p (fun w => mix q (fun u => L u w)) = mix q (fun u => mix p (L u)) := by
  apply law_weights
  intro x
  exact Probe.swap p q (fun w u => (L u w).w x)

theorem abs_scan (μ : Probe.Law J) (y : J → Query W)
    (F G : Probe.Law W → ℝ) (T : ℕ) (q : Probe.Law W) :
    |scan μ y F T q - scan μ y G T q| ≤ scan μ y (fun t => |F t - G t|) T q := by
  rw [← scan_transcripts,← scan_transcripts,← scan_transcripts,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  unfold informed
  rw [← avg_sub]
  exact abs_avg _ _

/-- A packet law is conditional on its public type. All symbols in a
packet can be correlated. The tags here refer to the *old* sides. -/
structure Packet (A U : Type) [Fintype U] (k : ℕ) where
  law : Probe.Law U
  request : U → Fin k → A

namespace Tables

variable [Fintype I] [Nonempty I] {k : ℕ}
    (T : Tables A I S) (words : W → S → A) (B : Packet A U k)

def deliver (w : W) : Probe.Law (Fin k → I) :=
  mix B.law fun u => T.kernel words (B.request u) w

def score (p : A → ℝ) (q : Probe.Law W) :=
  avg (uniform (Fin k → I)) fun j =>
    cash (avg B.law fun u => surrogate (T.tests words) p (B.request u) q j)

def invoice (q : Probe.Law W) (μ : Probe.Law J) (y : J → Query W) (N : ℕ) :=
  ∑ t ∈ range N, (Profile.entropy (mix q (pins μ y t)) + log (Fintype.card (Fin k → I)) -
    Profile.entropy (mix q (wire (pins μ y t) (fun w _ => T.deliver words B w))))

theorem invoice_eq (q : Probe.Law W) (μ : Probe.Law J) (y : J → Query W) (N : ℕ) :
    T.invoice words B q μ y N = scan μ y
      (fun t => flatCost (mix B.law (fun u => mix t (T.kernel words (B.request u))))) N q := by
  unfold invoice
  rw [scan_entropy]
  have he (t : Probe.Law W) : mix t (T.deliver words B) =
      mix B.law (fun u => mix t (T.kernel words (B.request u))) :=
    mix_swap t B.law (fun u => T.kernel words (B.request u))
  simp_rw [he]

def charge (q : Probe.Law W) (p : A → ℝ) (N : ℕ) (ε D C r : ℝ) :=
  price C r * avg B.law (fun u =>
    offerBill (T.tests words) p N q ε D (B.request u) k) + 4*ε^3*N*r

theorem packet_invoice {D : ℝ} {μ : Probe.Law J} {y : J → Query W}
    (cover : ∀ b, Covers μ y (uniform I) (fun i => T.tests words (i,b)) D)
    (p : A → ℝ) (hp : ∀ b, p b ∈ Set.Ioc (0:ℝ) 1)
    (N : ℕ) (q : Probe.Law W) {ε C r : ℝ} (hε : 0 ≤ ε)
    (hc : (Fintype.card I:ℝ)^k ≤ C) (hc' : ∀ u, normalizer p (B.request u) ≤ C) (hr : 0 < r) :
    4*ε^3 * |T.invoice words B q μ y N - scan μ y (T.score words B p) N q| ≤
      T.charge words B q p N ε D C r := by
  rw [invoice_eq]
  apply (mul_le_mul_of_nonneg_left (abs_scan _ _ _ _ _ _) (by positivity : 0 ≤ 4*ε^3)).trans
  exact global_attachments cover p hp N q ε hε B.law B.request (fun u => T.legal (B.request u))
    (fun _ => T.includes _) (fun u => T.kernel words (B.request u))
    (fun _ => T.weighted words _) hc hc' hr

/-- Subtracting the two increments cancels the entire base and the
ordered-tuple volume, before we estimate either approximation. -/
theorem packet_difference {V : Type} [Fintype V] (R : Packet A V k)
    {D : ℝ} {μ : Probe.Law J} {y : J → Query W}
    (cover : ∀ b, Covers μ y (uniform I) (fun i => T.tests words (i,b)) D)
    (p : A → ℝ) (hp : ∀ b, p b ∈ Set.Ioc (0:ℝ) 1)
    (N : ℕ) (q : Probe.Law W) {ε C r : ℝ} (hε : 0 ≤ ε)
    (hc : (Fintype.card I:ℝ)^k ≤ C)
    (hb : ∀ u, normalizer p (B.request u) ≤ C)
    (hr' : ∀ u, normalizer p (R.request u) ≤ C) (hr : 0 < r) :
    4*ε^3 * (∑ t ∈ range N,
      (Profile.entropy (mix q (wire (pins μ y t) (fun w _ => T.deliver words R w))) -
       Profile.entropy (mix q (wire (pins μ y t) (fun w _ => T.deliver words B w))))) ≤
      4*ε^3 * (scan μ y (T.score words B p) N q - scan μ y (T.score words R p) N q) +
        T.charge words B q p N ε D C r + T.charge words R q p N ε D C r := by
  have h₁ := T.packet_invoice words B cover p hp N q hε hc hb hr
  have h₂ := T.packet_invoice words R cover p hp N q hε hc hr' hr
  have h₃ := mul_le_mul_of_nonneg_left
    (le_abs_self (T.invoice words B q μ y N - scan μ y (T.score words B p) N q))
    (show 0 ≤ 4*ε^3 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left
    (neg_le_abs (T.invoice words R q μ y N - scan μ y (T.score words R p) N q))
    (show 0 ≤ 4*ε^3 by positivity)
  replace h₁ := h₃.trans h₁
  replace h₂ := h₄.trans h₂
  simp only [invoice,sum_sub_distrib] at h₁ h₂ ⊢
  linarith

end Tables
end Response.SATGraph
