module

public import Response.SATGraph.Insertion
@[expose] public section

/-!
# The addition experiment, disintegrated at the common old graph

We keep the role random until *after* the physical graph has been
observed. Its true marginal (on all roles together) pays for the target
entropy; no log cost for naming that role is hidden in this estimate.
-/

open scoped Classical
open Real Finset Response.Observation Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite
open Pairing

variable {W X L R U V A I Y : Type} [Fintype W] [Fintype X] [Fintype L] [Fintype R]
    [Fintype U] [Fintype V] [Fintype A] [Fintype I] [Fintype Y]
    {h m n t N : ℕ} [NeZero n]
    (l' : W → U → A) (r' : W → V → A) (l : W → Fin n → L → A) (r : W → Fin n → R → A)
    (x : W → Fin n → X)
    (g : X → Fin h → Bool × A)
    (e : Fin n → ((L ⊕ R) ⊕ Fin h) ≃ (U ⊕ V))
    (he : ∀ z i a, col (l' z) (r' z) (e i a) = Sum.elim (col (l z i) (r z i)) (g (x z i)) a)
    (τ : Probe.Law W) (p : Probe.Law A) (j : W → Fin n → I → Bool)
    (E : W × Fin n × (Fin m → A) → Prop)
    (positive : bad (context (uniform (Fin n)) τ p m) E < 1)

def added :=
  bitMix (after (context (uniform (Fin n)) τ p m) (keep E)) fun z =>
    insert (g (x z.1 z.2.1)) (e z.2.1) (he z.1 z.2.1) (pile z.2.2) (j z.1 z.2.1)

include positive

omit [Fintype X] in
theorem addition_view
    (fit : ∀ z, E z → ∀ a, pile z.2.2 a + h ≤ cap (l z.1 z.2.1) (r z.1 z.2.1) a)
    (F : Record (U ⊕ V) I → ℝ) :
    bitAvg (added l' r' l r x g e he τ p j E) F =
      avg (after (context (uniform (Fin n)) τ p m) (keep E)) (fun z =>
        avg (uniform (Pool flip (col (l z.1 z.2.1) (r z.1 z.2.1))
          ((deck (l z.1 z.2.1) (r z.1 z.2.1)).deal (pile z.2.2) (compatible _ _)).stock))
          (fun T => Fresh.assign (g (x z.1 z.2.1)) (e z.2.1) (he z.1 z.2.1)
            flip_flip (j z.1 z.2.1) T.val F)) := by
  rw [added,bitMix_avg,← select_image positive,avg_push,avg_push]
  apply congrArg (avg _)
  funext z
  apply insert_mean
  simpa only [Fintype.card_fin] using fit z.val z.property

theorem paid_addition {d δ c ε : ℝ}
    (band : ∀ z, E z → Band p N d (pile (l z.1 z.2.1)) ∧
      Band p N d (pile (r z.1 z.2.1)) ∧ Band p m d (pile z.2.2))
    (hs : ∀ a, 2*d+h ≤ ((N:ℝ)-m)*p.w a)
    (hd : 0 ≤ δ)
    (hu : ∀ a, ((N:ℝ)-m)*p.w a + 2*d + h ≤ (N*p.w a-d)*δ)
    (o : A) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hp : ∀ a, 0 < p.w a) (ht : ∀ a, 4*c / √(((m:ℝ)+1)*p.w a) ≤ ε)
    (q : Probe.Law X) (hx : push τ x = iid q (Fin n))
    (hm : ∀ a, avg q (fun v => (pile (fun i => (g v i).2) a:ℝ)) = h*p.w a)
    (seen : W → Y) (code : Y → I → Bool)
    (mask : ∀ z, Mask n t (j z) (code (seen z))) :
    let b := bad (context (uniform (Fin n)) τ p m) E
    let k := Fintype.card (pairSpace U V ⊕ I)
    bitEntropy (added l' r' l r x g e he τ p j E) ≤
      Profile.entropy (target τ p (m+h)
        fun w v => screen (l' w) (r' w) (seen w) v) +
      (h*δ*(h*(8*c)) + b * (k*c) + c*t/n +
        (4*c * (Fintype.card A * ((h:ℝ)/√(n:ℝ))) + 4*(h:ℝ)^2*ε)) + k*exp (-c) := by
  let word := fun v => List.ofFn (fun i => (g v i).2)
  have hmean : ∀ a, centre q word a = h*p.w a := by
    intro a
    simpa only [centre,word,pile_vector] using hm a
  refine copy_addition (fun z => deck (l' z) (r' z)) (fun z => col (l' z) (r' z))
    (fun z => compatible (l' z) (r' z)) τ p j (fun z => code (seen z))
    flip_flip o hc hε hp ht q x hx word (by intro v; simp [word]) hmean mask E
    (fun z => insert (g (x z.1 z.2.1)) (e z.2.1) (he z.1 z.2.1)
      (pile z.2.2) (j z.1 z.2.1)) positive ?_
    (fun z v => screen (l' z) (r' z) (seen z) v) code (fun z v => copy_screen _ _ _ _ _)
  intro z hz
  obtain ⟨hl,hr,hv⟩ := band z hz
  have hstep := insert_band (g (x z.1 z.2.1)) (e z.2.1) (he z.1 z.2.1)
    (pile z.2.2) (j z.1 z.2.1) hl hr hv (by simpa only [Fintype.card_fin] using hs) hd
    (by simpa only [Fintype.card_fin] using hu) hc
  simpa only [trial,word,pile_vector,enlarged,Fintype.card_fin] using hstep

end Response.SATGraph.Bipartite
