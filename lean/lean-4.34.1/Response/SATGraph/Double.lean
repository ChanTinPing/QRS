module

public import Response.SATGraph.Fitted
@[expose] public section

/-!
# Public directed edge sets and doubled incidence bits

The graph paid for in the repair entropy carries one copy of every
edge, oriented left to right. Physical edit costs were measured with
bits for both orientations. Duplicating the edge never raises entropy.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {S I W X Y : Type} [Fintype S] [Fintype I] [Fintype W] [Fintype X] [Fintype Y]

abbrev BitLaw (S I : Type) [Fintype S] [Fintype I] := Probe.Law (Record S I)

def bitMix (q : Probe.Law W) (R : W → BitLaw S I) : BitLaw S I := mix q R

def bitEntropy (q : BitLaw S I) := Profile.entropy q

def bitAvg (q : BitLaw S I) (f : Record S I → ℝ) := avg q f

theorem bitMix_avg (q : Probe.Law W) (R : W → BitLaw S I) (f : Record S I → ℝ) :
    bitAvg (bitMix q R) f = avg q (fun x => bitAvg (R x) f) := avg_mix q R f

theorem bit_ext {p q : BitLaw S I} (h : ∀ f, bitAvg p f = bitAvg q f) : p = q :=
  law_ext h

def double (code : Y → I → Bool) (z : Y × Set (S × S)) : Record S I :=
  Sum.elim (fun x => decide (x ∈ z.2 ∨ x.swap ∈ z.2)) (code z.1)

def copy (code : Y → I → Bool) (s : Probe.Law (Y × Set (S × S))) : BitLaw S I :=
  push s (double code)

theorem copy_entropy (code : Y → I → Bool) (s : Probe.Law (Y × Set (S × S))) :
    Profile.entropy (copy code s) ≤ Profile.entropy s :=
  entropy_push_le s _

theorem copy_target (code : Y → I → Bool) (τ : Probe.Law W) (p : Probe.Law X) (m : ℕ)
    (u : W → (X → ℕ) → Probe.Law (Y × Set (S × S))) :
    copy code (target τ p m u) = target τ p m (fun w v => copy code (u w v)) := by
  apply law_ext
  intro F
  simp only [copy,target,avg_push,avg_mix]

theorem copy_push (code : Y → I → Bool) (p : Probe.Law W) (f : W → Y × Set (S × S)) :
    copy code (push p f) = push p (fun w => double code (f w)) := by
  apply law_ext
  intro F
  simp only [copy,avg_push]

namespace Bipartite
open Pairing

variable {L R A : Type} [Fintype L] [Fintype R] [Fintype A]
  (l : L → A) (r : R → A) (code : Y → I → Bool)

omit [Fintype L] [Fintype R] [Fintype I] [Fintype Y] [Fintype A] in
theorem double_eq (P : Pairing flip (col l r)) (y : Y) :
    double code (y,visible l r P) = P.showBits (code y) := by
  funext z
  rcases z with z|z
  · have h : z ∈ visible l r P ∨ z.swap ∈ visible l r P ↔ P.adj z.1 z.2 := by
      constructor
      · rintro (e|e)
        · exact e.1
        · exact P.symm e.1
      · intro e
        cases hx : (col l r z.1).1
        · exact Or.inl ⟨e,hx⟩
        · exact Or.inr ⟨P.symm e,by
            change (col l r z.2).1 = false
            rw [P.typed e]
            simp [flip,hx]⟩
    simp only [double,showBits,incidence,Sum.elim_inl,h]
  · rfl

theorem copy_screen (y : Y) (v : A → ℕ) :
    copy code (screen l r y v) = (deck l r).output (compatible l r) (code y) v := by
  rw [screen,copy_push]
  simp only [double_eq]
  rfl

end Bipartite
open Response.Observation Response.ER.Pins

section Addition
variable {S I W X U Y : Type} [Fintype S] [Fintype I] [Fintype W] [Fintype X]
    [Fintype U] [Fintype Y] [DecidableEq X]
    (D : W → Deck X S) {A : Type} [Fintype A] {rev : A → A}
    (w : W → S → A) (ok : ∀ z, (D z).Compatible rev (w z))

theorem copy_addition {h m n t : ℕ} [NeZero n]
    (τ : Probe.Law W) (p : Probe.Law X)
    (j : W → Fin n → I → Bool) (u : W → I → Bool)
    (rev₂ : Function.Involutive rev) (o : X) {c ε : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hp : ∀ a, 0 < p.w a) (ht : ∀ a, 4*c / √(((m:ℝ)+1)*p.w a) ≤ ε)
    (q : Probe.Law U) (x : W → Fin n → U) (hx : push τ x = iid q (Fin n))
    (word : U → List X) (hlen : ∀ v, (word v).length = h)
    (hm : ∀ a, centre q word a = h*p.w a)
    (mask : ∀ z, Mask n t (j z) (u z))
    (P : W × Fin n × (Fin m → X) → Prop)
    (R : W × Fin n × (Fin m → X) → BitLaw S I)
    {a : ℝ}
    (positive : bad (context (uniform (Fin n)) τ p m) P < 1)
    (local_step : ∀ z, P z →
      OnRecord c (R z) (trial D w ok j (fun y i => word (x y i)) z) a)
    (G : W → (X → ℕ) → Probe.Law (Y × Set (S × S)))
    (code : Y → I → Bool)
    (copy_eq : ∀ z v, copy code (G z v) = layer D w ok u z v) :
    Profile.entropy (mix (after (context (uniform (Fin n)) τ p m) (keep P)) R) ≤
      Profile.entropy (target τ p (m+h) G) +
      (a + bad (context (uniform (Fin n)) τ p m) P * (Fintype.card ((S × S) ⊕ I)*c) +
        c*t/n + (4*c * (Fintype.card X * ((h:ℝ)/√(n:ℝ))) + 4*(h:ℝ)^2*ε)) +
          Fintype.card ((S × S) ⊕ I)*exp (-c) := by
  have hs := addition_bound D w ok τ p j u rev₂ o hc he hp ht q x hx word hlen hm
    mask (keep P) R (a:=a) (fun z hz => local_step z (by
      by_contra hn
      have hP : 0 < prob (context (uniform (Fin n)) τ p m) (keep P) :=
        by unfold bad at positive; linarith
      unfold after at hz
      split at hz
      · simp [keep,hn] at hz
      · contradiction))
  rw [target_cloud] at hs
  have hu := copy_entropy code (target τ p (m+h) G)
  rw [copy_target] at hu
  simp only [copy_eq] at hu
  exact hs.trans (add_le_add (add_le_add hu le_rfl) le_rfl)

end Addition

end Response.SATGraph
