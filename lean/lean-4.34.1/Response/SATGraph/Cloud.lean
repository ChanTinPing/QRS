module

public import Response.SATGraph.ShortOrder
@[expose] public section

/-!
# Smoothing a random kernel, not a point in a chosen coupling

The auxiliary randomness may live on a different alphabet for each word
and count vector. The same conclusion holds after conditioning the
addition experiment on a high-probability event depending on the roles,
all the words, and the request histogram.
-/

open scoped Classical
open Finset Real Response.Observation Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A W U V Y I : Type} [Fintype A] [DecidableEq A] [Fintype W]
  [Fintype U] [Fintype V] [Fintype Y] [Fintype I]
  (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ) (K : W → Counts A → Probe.Law Y)

def context (q : Probe.Law U) (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ) :=
  joint τ (fun _ => joint q (fun _ => iid p (Fin m)))

def cloudy (L : W → U → List A) (z : W × U × (Fin m → A)) :=
  K z.1 (vector (List.ofFn z.2.2) + vector (L z.1 z.2.1))

theorem cloud_avg (q : Probe.Law U) (L : W → U → List A) (F : Y → ℝ) :
    avg (mix (context q τ p m) (cloudy m K L)) F =
      avg τ (fun w => avg q (fun u => smooth p m (fun v => avg (K w v) F) (vector (L w u)))) := by
  simp only [context,avg_mix,avg_joint,cloudy,smooth]
  apply congrArg (avg τ)
  funext w
  apply congrArg (avg q)
  funext u
  exact histogram_walk p m (fun v => avg (K w (v+vector (L w u))) F)

variable (e : Y → I → Bool) (o : A) {c ε : ℝ} (he : 0 ≤ ε)
  (hd : ∀ w a v, ShortOrder e c (K w (v + unit a)) (K w (v + unit o)) (4*c))
  (hp : ∀ a, 0 < p.w a) (ht : ∀ a, 4*c / √(((m:ℝ)+1)*p.w a) ≤ ε)
include he hd hp ht

theorem cloud_short (q : Probe.Law U) (q' : Probe.Law V)
    (L : W → U → List A) (R : W → V → List A) {h : ℕ}
    (hl : ∀ w u, (L w u).length = h) (hr : ∀ w v, (R w v).length = h) :
    ShortOrder e c (mix (context q τ p m) (cloudy m K L))
      (mix (context q' τ p m) (cloudy m K R))
      (4*c * driftCost τ q q' L R + 4*(h:ℝ)^2*ε) := by
  intro F hf
  let f (w : W) (v : Counts A) := avg (K w v) F
  have bound (w : W) (a : A) (v : Counts A) : |delta (f w) o a v| ≤ 4*c := by
    unfold delta f
    exact abs_sub_le_iff.mpr ⟨by linarith [(hd w a v) F hf],
      by linarith [(hd w a v).reflect F hf]⟩
  have hpt := Probe.mono τ fun w => (le_abs_self _).trans
    (Observation.perturbation q q' (L w) (R w) (hl w) (hr w) p m (f w) o he (bound w) hp ht)
  rw [Observation.avg_sub,Probe.add,Probe.scale,avg_const] at hpt
  rw [cloud_avg,cloud_avg]
  exact sub_le_iff_le_add'.mp hpt

theorem macro_cloud {n h : ℕ} [NeZero n]
    (q : Probe.Law U) (x : W → Fin n → U) (hx : push τ x = iid q (Fin n))
    (word : U → List A) (hlen : ∀ u, (word u).length = h)
    (hm : ∀ a, centre q word a = h*p.w a) (hc : 0 ≤ c) :
    ShortOrder e c (mix (context (uniform (Fin n)) τ p m)
      (cloudy m K (fun w i => word (x w i))))
      (mix (context (iid p (Fin h)) τ p m) (cloudy m K (fun _ v => List.ofFn v)))
      (4*c * (Fintype.card A * ((h:ℝ)/√(n:ℝ))) + 4*(h:ℝ)^2*ε) := by
  apply ShortOrder.mono (cloud_short τ p m K e o he hd hp ht (uniform (Fin n)) (iid p (Fin h))
    (fun w i => word (x w i)) (fun _ v => List.ofFn v) (fun _ _ => hlen _) (by simp))
  exact add_le_add (mul_le_mul_of_nonneg_left (macro_drift τ q p n h x hx word hlen hm)
    (by positivity)) le_rfl

theorem macro_observed {n h : ℕ} [NeZero n] [DecidableEq I]
    (q : Probe.Law U) (x : W → Fin n → U) (hx : push τ x = iid q (Fin n))
    (word : U → List A) (hlen : ∀ u, (word u).length = h)
    (hm : ∀ a, centre q word a = h*p.w a) (hc : 0 ≤ c) (hin : Function.Injective e)
    (H : Query (W × Fin n × (Fin m → A))) (R : W × Fin n × (Fin m → A) → Probe.Law Y)
    {a : ℝ}
    (local_step : ∀ z, 0 < (after (context (uniform (Fin n)) τ p m) H).w z →
      ShortOrder e c (R z) (cloudy m K (fun w i => word (x w i)) z) a) :
    Profile.entropy (mix (after (context (uniform (Fin n)) τ p m) H) R) ≤
      Profile.entropy (mix (context (iid p (Fin h)) τ p m) (cloudy m K (fun _ v => List.ofFn v))) +
      (a + (1-prob (context (uniform (Fin n)) τ p m) H) * (Fintype.card I*c) +
        (4*c * (Fintype.card A * ((h:ℝ)/√(n:ℝ))) + 4*(h:ℝ)^2*ε)) +
          Fintype.card I*exp (-c) := by
  let r := context (uniform (Fin n)) τ p m
  let S := cloudy m K (fun w i => word (x w i))
  have hs := ShortOrder.random (after r H) R S (fun _ => a) local_step
  rw [avg_const] at hs
  have hu := (hs.trans (ShortOrder.restrict r H S hc)).trans
    (macro_cloud τ p m K e o he hd hp ht q x hx word hlen hm hc)
  exact hu.weaken hc hin

end Response.SATGraph
