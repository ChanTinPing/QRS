module

public import Response.SATGraph.Frames
@[expose] public section

/-!
# Reordering the random pin addresses past the old prefix

The addresses are sampled before the physical trial on the larger graph,
but their product law can equally be sampled after the old state. No
softening of the condition on the inventory is needed for this exchange.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {Z K A J : Type} [Fintype Z] [Fintype K] [Fintype A] [Fintype J]
    {m : ℕ} (q : Probe.Law Z) (r : Probe.Law K) (p : Probe.Law A)
    (E : Z × (Fin m → A) → Prop)

def cross := joint q (fun _ => r)

def augment (E : Z × (Fin m → A) → Prop) (z : (Z × K) × (Fin m → A)) :=
  E (z.1.1,z.2)

open Bipartite

theorem sample_cross (F : (Z × K) × (Fin m → A) → ℝ) :
    avg (sample (cross q r) p (Fin m)) F =
      avg (sample q p (Fin m)) (fun z => avg r (fun i => F ((z.1,i),z.2))) := by
  simp only [cross,sample,avg_joint]
  apply congrArg (avg _)
  funext z
  exact Probe.swap r (iid p (Fin m)) (fun i u => F ((z,i),u))

theorem augment_mass :
    prob (sample (cross q r) p (Fin m)) (keep (augment E)) =
      prob (sample q p (Fin m)) (keep E) := by
  rw [prob,sample_cross]
  apply congrArg (avg _)
  funext z
  exact avg_const r ((keep E).bit z)

theorem augment_bad :
    bad (sample (cross q r) p (Fin m)) (augment E) =
      bad (sample q p (Fin m)) E := congrArg (fun a => 1-a) (augment_mass q r p E)

theorem after_cross (h : bad (sample q p (Fin m)) E < 1)
    (F : (Z × K) × (Fin m → A) → ℝ) :
    avg (after (sample (cross q r) p (Fin m)) (keep (augment E))) F =
      avg (after (sample q p (Fin m)) (keep E))
        (fun z => avg r (fun i => F ((z.1,i),z.2))) := by
  have hm : 0 < prob (sample q p (Fin m)) (keep E) := by unfold bad at h; linarith
  apply mul_left_cancel₀ hm.ne'
  conv_lhs => lhs; rw [← augment_mass q r p E]
  rw [bayes,bayes,sample_cross]
  apply congrArg (avg _)
  funext z
  exact Probe.scale r ((keep E).bit z) (fun i => F ((z.1,i),z.2))

def replies (f : J → Bool) {t : ℕ} (addr : Fin t → J) : Window.Transcript J t :=
  fun i => (addr i, f (addr i))

omit [Fintype Z] in
theorem ask_truth (μ : Probe.Law J) (f : J → Z → Bool) (z : Z) :
    ask μ (fun i => truth (f i)) z = push μ (fun i => (i, f i z)) := by
  apply law_ext
  intro F
  rw [ask,avg_joint,avg_push]
  apply congrArg (avg μ)
  funext i
  cases hx : f i z <;> simp [avg,toss,truth,Pins.flip,hx]

omit [Fintype Z] in
theorem pins_truth (μ : Probe.Law J) (f : J → Z → Bool) (z : Z) (t : ℕ) :
    pins μ (fun i => truth (f i)) t z =
      push (iid μ (Fin t)) (replies (fun i => f i z)) := by
  rw [pins,ask_truth,← push_iid]
  rfl

end Response.SATGraph
