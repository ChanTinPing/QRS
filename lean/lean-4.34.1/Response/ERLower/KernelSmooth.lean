module

public import Response.SATGraph.Smoothed
public import Response.SATGraph.Normalization
@[expose] public section

/-! Count smoothing requires only pairwise couplings of the physical
output laws under single request swaps.  A common global sampler
for every histogram is convenient, but mathematically unnecessary. -/
open scoped Classical
open Finset Real Response.ER Response.ER.Probe Response.Observation
noncomputable section
namespace Response.ERLower
open Response.SATGraph

variable {W A U V I Y : Type} [Fintype W] [Fintype A] [DecidableEq A]
  [Fintype U] [Fintype V] [Fintype I] [DecidableEq I] [Fintype Y]

def noisyChannel (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ)
    (K : W → Counts A → Probe.Law Y) (q : Probe.Law U) (L : W → U → List A) : Probe.Law Y :=
  mix τ (fun w => mix q (fun u => mix (iid p (Fin m))
    (fun z => K w (vector (List.ofFn z)+vector (L w u)))))

theorem noisy_channel_mean (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ)
    (K : W → Counts A → Probe.Law Y) (q : Probe.Law U) (L : W → U → List A) (F : Y → ℝ) :
    avg (noisyChannel τ p m K q L) F =
      avg τ (fun w => avg q (fun u =>
        smooth p m (fun v => avg (K w v) F) (vector (L w u)))) := by
  simp only [noisyChannel, avg_mix, smooth]
  apply congrArg (avg _)
  funext w
  apply congrArg (avg _)
  funext u
  exact histogram_walk p m (fun v => avg (K w (v+vector (L w u))) F)

def Move.flip {q p : Probe.Law Y} {b : ℝ} {e : Y → I → Bool} {c : ℝ}
    (a : Move e c q p b) : Move e c p q b where
  joint := push a.joint Prod.swap
  first := by
    apply law_ext; intro f
    exact (show avg (push (push a.joint Prod.swap) Prod.fst) f = avg (push a.joint Prod.snd) f by
      simp only [avg_push,Prod.swap]).trans (congrArg (fun z => avg z f) a.second)
  second := by
    apply law_ext; intro f
    exact (show avg (push (push a.joint Prod.swap) Prod.snd) f = avg (push a.joint Prod.fst) f by
      simp only [avg_push,Prod.swap]).trans (congrArg (fun z => avg z f) a.first)
  cost := by rw [avg_push]; simpa only [Prod.swap,distance_reverse e c] using a.cost

omit [DecidableEq I] in
theorem noisy_channel_test (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ)
    (K : W → Counts A → Probe.Law Y) (q : Probe.Law U) (q' : Probe.Law V)
    (L : W → U → List A) (R : W → V → List A) {h : ℕ}
    (hl : ∀ w u, (L w u).length=h) (hr : ∀ w v, (R w v).length=h)
    (o : A) (e : Y → I → Bool) (c : ℝ) {D ε : ℝ} (hε : 0≤ε)
    (localCoupling : ∀ w a v, Move e c (K w (v+unit a)) (K w (v+unit o)) D)
    (hp : ∀ a, 0<p.w a) (ht : ∀ a, D/√(((m:ℝ)+1)*p.w a)≤ε)
    (F : Y → ℝ) (hf : IsShort e c F) :
    |avg (noisyChannel τ p m K q L) F-avg (noisyChannel τ p m K q' R) F| ≤
      D*driftCost τ q q' L R+4*(h:ℝ)^2*ε := by
  have hc (w : W) (a : A) (v : Counts A) :
      |delta (fun t => avg (K w t) F) o a v|≤D := by
    rw [delta,abs_le]
    have h₁ := (localCoupling w a v).compare e c hf
    have h₂ := (Move.flip (localCoupling w a v)).compare e c hf
    constructor <;> linarith
  rw [noisy_channel_mean,noisy_channel_mean,← Observation.avg_sub]
  calc
    _ ≤ avg τ (fun w => |avg q (fun u => smooth p m (fun v => avg (K w v) F) (vector (L w u))) -
        avg q' (fun v => smooth p m (fun v => avg (K w v) F) (vector (R w v)))|) := by
      exact Response.SATGraph.abs_avg _ _
    _ ≤ _ := by
      have h := Probe.mono τ (fun w => Observation.perturbation q q' (L w) (R w)
        (hl w) (hr w) p m (fun v => avg (K w v) F) o hε (hc w) hp ht)
      rw [Probe.add,Probe.scale,avg_const] at h
      exact h

theorem noisy_channel_entropy (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ)
    (K : W → Counts A → Probe.Law Y) (q : Probe.Law U) (q' : Probe.Law V)
    (L : W → U → List A) (R : W → V → List A) {h : ℕ}
    (hl : ∀ w u, (L w u).length=h) (hr : ∀ w v, (R w v).length=h)
    (o : A) (e : Y → I → Bool) (he : Function.Injective e) {c D ε : ℝ}
    (hc : 0≤c) (hε : 0≤ε)
    (localCoupling : ∀ w a v, Move e c (K w (v+unit a)) (K w (v+unit o)) D)
    (hp : ∀ a, 0<p.w a) (ht : ∀ a, D/√(((m:ℝ)+1)*p.w a)≤ε)
    {Q P : Probe.Law Y} {a b : ℝ}
    (add : Move e c Q (noisyChannel τ p m K q L) a)
    (target : Move e c (noisyChannel τ p m K q' R) P b) :
    Profile.entropy Q-Profile.entropy P≤D*driftCost τ q q' L R+
      4*(h:ℝ)^2*ε+a+b+Fintype.card I*exp (-c) := by
  obtain ⟨F,hf,hcomp⟩ := Observation.compare_entropy e he hc P Q
  have hstep := (le_abs_self _).trans
    (noisy_channel_test τ p m K q q' L R hl hr o e c hε localCoupling hp ht F hf)
  linarith [add.compare e c hf,target.compare e c hf]

end Response.ERLower

#print axioms Response.ERLower.noisy_channel_entropy
