module

public import Response.Observation.Hamming
public import Response.Observation.Increment
public import Response.SATGraph.Processing
@[expose] public section

/-!
# A finite count-smoothing inequality on observable laws

All common randomness, including the sampled words, the order within
each colour and the global pins, can be in W. Counts are first smoothed
by m independent requests. The two bounded increments need not be close
in distribution: we charge only the difference of their conditional
mean histograms.
-/

open scoped Classical
open Finset Real Response.ER Response.ER.Probe Response.Observation
noncomputable section
namespace Response.SATGraph

variable {W A U V I Y : Type} [Fintype W] [Fintype A] [DecidableEq A] [Fintype U] [Fintype V]
    [Fintype I] [DecidableEq I] [Fintype Y] {m h : ℕ}

omit [DecidableEq A] in
theorem iid_cons (p : Probe.Law A) (f : (Fin (m+1) → A) → ℝ) :
    avg (iid p _) f = avg p fun a => avg (iid p (Fin m))
      fun z => f (Fin.cons (α := fun _ => A) a z) := by
  let e : A × (Fin m → A) ≃ (Fin (m+1) → A) := Fin.consEquiv (fun _ => A)
  simp only [Probe.avg]
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [iid,e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem histogram_walk (p : Probe.Law A) (m : ℕ) (g : Counts A → ℝ) :
    avg (iid p (Fin m)) (fun z => g (vector (List.ofFn z))) = walk p m g := by
  induction m generalizing g with
  | zero =>
    simp [vector,walk]
  | succ m ih =>
    rw [iid_cons,walk]
    apply congrArg (avg p)
    funext a
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    convert ih (fun v => g (v + unit a)) using 1
    apply congrArg (avg _)
    funext z
    simp [vector,add_comm]

/-- The observation map, not a law on labelled growth histories. -/
def noisyCounts (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ)
    (K : W → Counts A → Y) (q : Probe.Law U) (L : W → U → List A) : Probe.Law Y :=
  mix τ fun w => mix q fun u => push (iid p (Fin m))
    (fun z => K w (vector (List.ofFn z) + vector (L w u)))

theorem noisy_avg (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ)
    (K : W → Counts A → Y) (q : Probe.Law U) (L : W → U → List A) (F : Y → ℝ) :
    avg (noisyCounts τ p m K q L) F =
      avg τ fun w => avg q fun u => smooth p m (fun v => F (K w v)) (vector (L w u)) := by
  simp only [noisyCounts,avg_mix,avg_push,smooth]
  apply congrArg (avg τ)
  funext w
  apply congrArg (avg q)
  funext u
  exact histogram_walk p m (fun v => F (K w (v + vector (L w u))))

variable (e : Y → I → Bool) (c : ℝ)

def IsShort (e : Y → I → Bool) (c : ℝ) (F : Y → ℝ) :=
  ∀ y z, F z ≤ F y + distance e c z y

/-- A joint law witnessing the cost of changing observations; it need
not witness anything about the hidden words or their distributions. -/
structure Move (e : Y → I → Bool) (c : ℝ) (q p : Probe.Law Y) (b : ℝ) where
  joint : Probe.Law (Y × Y)
  first : push joint Prod.fst = q
  second : push joint Prod.snd = p
  cost : avg joint (fun a => distance e c a.1 a.2) ≤ b

omit [DecidableEq I] in
theorem Move.compare {q p : Probe.Law Y} {b : ℝ} (a : Move e c q p b)
    {F : Y → ℝ} (hf : IsShort e c F) : avg q F ≤ avg p F + b := by
  obtain ⟨joint,hx,hy,hc⟩ := a
  rw [← hx,← hy,avg_push,avg_push]
  have h := Probe.mono joint (fun v => hf v.2 v.1)
  rw [Probe.add] at h
  exact h.trans (add_le_add le_rfl hc)

def driftCost (τ : Probe.Law W) (q : Probe.Law U) (q' : Probe.Law V)
    (L : W → U → List A) (R : W → V → List A) :=
  avg τ (fun w => ∑ a, |centre q (L w) a - centre q' (R w) a|)

omit [DecidableEq I] [Fintype Y] in
theorem distance_reverse (u v : Y) : distance e c u v = distance e c v u := by
  unfold distance
  apply sum_congr rfl
  intro i _
  simp [charge,eq_comm]

variable (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ)
    (K : W → Counts A → Y) (q : Probe.Law U) (q' : Probe.Law V)
    (L : W → U → List A) (R : W → V → List A)
    (hl : ∀ w u, (L w u).length = h) (hr : ∀ w v, (R w v).length = h)
    (o : A) {D ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ w b v, distance e c (K w (v + unit b)) (K w (v + unit o)) ≤ D)
    (hp : ∀ b, 0 < p.w b) (ht : ∀ b, D / √(((m:ℝ)+1)*p.w b) ≤ ε)

include hl hr he hd hp ht

omit [DecidableEq I] in
theorem noisy_short (F : Y → ℝ) (hf : IsShort e c F) :
    avg (noisyCounts τ p m K q L) F - avg (noisyCounts τ p m K q' R) F ≤
      D * driftCost τ q q' L R + 4*(h:ℝ)^2*ε := by
  have hbound (w : W) (b : A) (v : Counts A) : |delta (fun t => F (K w t)) o b v| ≤ D := by
    rw [delta,abs_le]
    have h₁ := hf (K w (v+unit o)) (K w (v+unit b))
    have h₂ := hf (K w (v+unit b)) (K w (v+unit o))
    rw [distance_reverse] at h₂
    constructor <;> linarith [hd w b v]
  have hpt := Probe.mono τ fun w => (le_abs_self _).trans
    (Observation.perturbation q q' (L w) (R w) (hl w) (hr w) p m
      (fun v => F (K w v)) o he (hbound w) hp ht)
  rw [Observation.avg_sub, Probe.add,Probe.scale,avg_const] at hpt
  rw [noisy_avg,noisy_avg]
  exact hpt

/-- Arbitrary further corrections are charged by their expected
Hamming costs. Q is the comparison (addition) law and P the target. -/
theorem smoothed_entropy (hin : Function.Injective e) (hc : 0 ≤ c)
    {Q P : Probe.Law Y} {a b : ℝ}
    (add : Move e c Q (noisyCounts τ p m K q L) a)
    (target : Move e c (noisyCounts τ p m K q' R) P b) :
    Profile.entropy Q - Profile.entropy P ≤ D * driftCost τ q q' L R +
      4*(h:ℝ)^2*ε + a + b + Fintype.card I * exp (-c) := by
  obtain ⟨F,hf,hcomp⟩ := Observation.compare_entropy e hin hc P Q
  have hstep := noisy_short e c τ p m K q q' L R hl hr o he hd hp ht F hf
  linarith [add.compare e c hf,target.compare e c hf]

end Response.SATGraph
