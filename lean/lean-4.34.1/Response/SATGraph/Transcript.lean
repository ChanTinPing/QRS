module

public import Response.SATGraph.Shannon
public import Response.SATGraph.Smoothed
public import Response.SATGraph.Tagged
@[expose] public section

/-!
# Physical transcripts and Bayesian continuation

The update at a reply of zero probability is immaterial. The chain rule
below keeps the public graph in the transcript, not the indices used to
generate its hidden configuration.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W X Y Z : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype Z]

def answer (K : W → Probe.Law X) (x : X) : Query W :=
  ⟨fun w => (K w).w x,fun w => (K w).nonneg x,fun w => max_one (K w) x⟩

def posterior (p : Probe.Law W) (K : W → Probe.Law X) (x : X) :=
  after p (answer K x)

def informed (p : Probe.Law W) (K : W → Probe.Law X)
    (G : Probe.Law W → ℝ) :=
  avg (mix p K) fun x => G (posterior p K x)

def wire (K : W → Probe.Law X) (L : W → X → Probe.Law Y) (w : W) :=
  joint (K w) (L w)

variable (p : Probe.Law W) (K : W → Probe.Law X) (L : W → X → Probe.Law Y)

theorem posterior_avg (x : X) (f : W → ℝ) :
    (mix p K).w x * avg (posterior p K x) f = avg p (fun w => (K w).w x * f w) :=
  bayes p (answer K x) f

theorem law_weights {q q' : Probe.Law X} (h : ∀ a, q.w a = q'.w a) : q = q' := by
  apply law_ext
  intro f
  apply sum_congr rfl
  intro x _
  rw [h]

theorem wire_law : mix p (wire K L) =
    joint (mix p K) (fun x => mix (posterior p K x) (fun w => L w x)) := by
  apply law_weights
  rintro ⟨x,y⟩
  exact (posterior_avg p K x (fun w => (L w x).w y)).symm

theorem posterior_wire {x : X} {y : Y} (hx : 0 < (mix p K).w x)
    (hy : 0 < (mix (posterior p K x) (fun w => L w x)).w y) :
    posterior p (wire K L) (x,y) = posterior (posterior p K x) (fun w => L w x) y := by
  apply law_ext
  intro f
  apply mul_left_cancel₀ (mul_pos hx hy).ne'
  have ha := posterior_avg p (wire K L) (x,y) f
  rw [wire_law] at ha
  simp only [joint] at ha
  rw [ha,mul_assoc,posterior_avg,posterior_avg]
  simp only [wire,joint,mul_assoc]

theorem informed_wire (G : Probe.Law W → ℝ) :
    informed p (wire K L) G = avg (mix p K)
      (fun x => informed (posterior p K x) (fun w => L w x) G) := by
  unfold informed
  rw [wire_law,avg_joint]
  apply avg_congr
  intro x hx
  apply avg_congr
  intro y hy
  exact congrArg G (posterior_wire p K L hx hy)

theorem informed_equiv (H : W → Probe.Law Y) (e : X ≃ Y)
    (he : ∀ w x, (H w).w (e x) = (K w).w x) (G : Probe.Law W → ℝ) :
    informed p H G = informed p K G := by
  have he₁ (x : X) : answer H (e x) = answer K x := by
    have h1 : (answer H (e x)).bit = (answer K x).bit := funext (fun w => he w x)
    cases ha : answer H (e x)
    cases hb : answer K x
    simp only [ha,hb] at h1
    congr
  unfold informed
  rw [avg_mix,avg_mix]
  apply congrArg (avg p)
  funext w
  symm
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  simp only [he,posterior,he₁]

theorem transcript_entropy (code : X × Y → Z)
    (h : ∀ u v, 0 < (mix p (wire K L)).w u → 0 < (mix p (wire K L)).w v →
      code u = code v → u = v) :
    Profile.entropy (push (mix p (wire K L)) code) =
      Profile.entropy (mix p K) + Real.log (Fintype.card Y) -
        avg (mix p K) (fun x => flatCost (mix (posterior p K x) (fun w => L w x))) := by
  rw [wire_law] at h ⊢
  exact entropy_coded _ _ _ h

theorem informed_const (q : Probe.Law X) (G : Probe.Law W → ℝ) :
    informed p (fun _ => q) G = G p := by
  have h₁ : mix p (fun _ => q) = q := law_weights fun x => avg_const p (q.w x)
  unfold informed
  rw [h₁]
  refine (avg_congr (g := fun _ => G p) ?_).trans (avg_const q _)
  intro x hx
  apply congrArg G
  apply law_ext
  intro f
  apply mul_left_cancel₀ hx.ne'
  have h := posterior_avg p (fun _ => q) x f
  rwa [h₁,Probe.scale] at h

theorem informed_scaled {q : Probe.Law W} {J : Query W} {x : X} {t : ℝ}
    (ht : ∀ w, (K w).w x = t * J.bit w) (G : Probe.Law W → ℝ) :
    (mix q K).w x * G (posterior q K x) = t * prob q J * G (after q J) := by
  have he : (mix q K).w x = t * prob q J := by simp only [mix,ht,Probe.scale,prob]
  by_cases hm : (mix q K).w x = 0
  · rw [← he,hm,zero_mul,zero_mul]
  have hp : posterior q K x = after q J := by
    apply law_ext
    intro f
    apply mul_left_cancel₀ hm
    rw [posterior_avg,he,mul_assoc,bayes]
    simp only [ht,mul_assoc,Probe.scale]
  rw [hp,he]

def toss (J : Query W) (w : W) : Probe.Law Bool where
  w b := if b then J.bit w else (Pins.flip J).bit w
  nonneg b := by split; exact J.nn w; exact (Pins.flip J).nn w
  total := by simp [Pins.flip]

theorem informed_toss (J : Query W) (G : Probe.Law W → ℝ) :
    informed p (toss J) G = Pins.observe p J G := by
  unfold informed avg
  rw [Fintype.sum_bool,
    informed_scaled (toss J) (x := true) (J := J) (t := 1) (fun _ => by simp [toss]) G,
    informed_scaled (toss J) (x := false) (J := Pins.flip J) (t := 1) (fun _ => by simp [toss]) G]
  simp only [one_mul,Pins.observe]

def ask (μ : Probe.Law X) (x : X → Query W) (w : W) : Probe.Law (X × Bool) :=
  joint μ (fun i => toss (x i) w)

theorem informed_ask (μ : Probe.Law X) (x : X → Query W) (G : Probe.Law W → ℝ) :
    informed p (ask μ x) G = Pins.draw μ x G p := by
  unfold informed avg
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,
    informed_scaled (ask μ x) (x := (i,true)) (J := x i) (t := μ.w i) (fun _ => rfl) G,
    informed_scaled (ask μ x) (x := (i,false)) (J := Pins.flip (x i)) (t := μ.w i) (fun _ => rfl) G]
  simp only [Pins.observe,mul_add,mul_assoc]

/-- A length-t transcript contains both the random queries and their answers. -/
def pins (μ : Probe.Law X) (x : X → Query W) (t : ℕ) (w : W) :=
  iid (ask μ x w) (Fin t)

theorem informed_next (μ : Probe.Law X) (x : X → Query W) (G : Probe.Law W → ℝ) (t : ℕ) :
    informed p (pins μ x (t+1)) G =
      Pins.draw μ x (fun q => informed q (pins μ x t) G) p := by
  let H := wire (ask μ x) (fun w _ => pins μ x t w)
  let e : (X × Bool) × (Fin t → X × Bool) ≃ (Fin (t+1) → X × Bool) := Fin.consEquiv (fun _ => X × Bool)
  have he (w : W) (z : (X × Bool) × (Fin t → X × Bool)) :
      (pins μ x (t+1) w).w (e z) = (H w).w z := by
    simp only [pins,H,e,Fin.consEquiv,Equiv.coe_fn_mk,iid,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ,wire,joint]
  rw [informed_equiv p H _ e he,← informed_ask]
  exact informed_wire _ _ _ _

theorem informed_zero (μ : Probe.Law X) (x : X → Query W) (G : Probe.Law W → ℝ) :
    informed p (pins μ x 0) G = G p := by
  have he : pins μ x 0 = fun _ => uniform (Fin 0 → X × Bool) := by
    funext w
    apply law_weights
    intro a
    simp [pins,iid,uniform]
  rw [he,informed_const]

theorem scan_transcripts (μ : Probe.Law X) (x : X → Query W) (G : Probe.Law W → ℝ) (T : ℕ) :
    (∑ t ∈ range T, informed p (pins μ x t) G) = scan μ x G T p := by
  induction T generalizing p with
  | zero => simp [scan]
  | succ T ih =>
    rw [sum_range_succ',informed_zero,scan,add_comm]
    rw [← funext ih]
    simp_rw [informed_next]
    simp only [draw,observe,mul_sum,← sum_add_distrib,Probe.avg_sum]

theorem pinned_increment (μ : Probe.Law X) (x : X → Query W) (L : W → Probe.Law Y)
    (t : ℕ) :
    Profile.entropy (mix p (wire (pins μ x t) (fun w _ => L w))) =
      Profile.entropy (mix p (pins μ x t)) + Real.log (Fintype.card Y) -
      informed p (pins μ x t) (fun q => flatCost (mix q L)) := by
  rw [wire_law,chain]
  simp only [flatCost,informed,avg_sub,avg_const]
  ring

/-- The entire observable entropy increment, not a chain of approximations
at intermediate posteriors. In particular the word of requested colours,
if internally sampled by L, does not appear in the conditioning. -/
theorem scan_entropy (μ : Probe.Law X) (x : X → Query W) (L : W → Probe.Law Y) (T : ℕ) :
    (∑ t ∈ range T, (Profile.entropy (mix p (pins μ x t)) + Real.log (Fintype.card Y) -
      Profile.entropy (mix p (wire (pins μ x t) (fun w _ => L w))))) =
      scan μ x (fun q => flatCost (mix q L)) T p := by
  rw [← scan_transcripts]
  apply sum_congr rfl
  intro t _
  rw [pinned_increment]
  ring

end Response.SATGraph
