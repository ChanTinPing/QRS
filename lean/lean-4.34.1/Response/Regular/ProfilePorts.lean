module

public import Response.Regular.StarProfile
public import Response.Regular.PlantedTypical
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.StarProfile
variable {C V E : Type} [Fintype C] [LinearOrder C] [Fintype V] [Fintype E]
    {n : ℕ} {p η : ℝ} {g : FixedInput C n p} (P : StarProfile V E g η)

def ports := inducedLaw wordLabel P.l

theorem close (a : Option C × Option C) :
    (inducedLaw wordLabel g.law).w a ≤ exp η * P.ports.w a ∧
    P.ports.w a ≤ exp η * (inducedLaw wordLabel g.law).w a :=
  ⟨induced_domination wordLabel (fun x => (P.rel x).1) a,
    induced_domination wordLabel (fun x => (P.rel x).2) a⟩

theorem support (a : Option C × Option C) (h : 0 < P.ports.w a) :
    (inducedLaw wordLabel g.law).w a =
      plantedLetter C p a.1 * plantedLetter C p a.2 / q p (Fintype.card C) := by
  have t := h.trans_le (P.close a).2
  rw [g.induced] at t ⊢
  split
  · rfl
  · rename_i h'
    simp [h'] at t

theorem upper (a : Option C × Option C) :
    P.ports.w a * q p (Fintype.card C) ≤ exp η * (plantedLetter C p a.1 * plantedLetter C p a.2) := by
  rcases (P.ports.nonneg a).eq_or_lt with e|h
  · rw [← e,zero_mul]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (g.letter _).le (g.letter _).le)
  have t := (P.close a).2
  rw [P.support a h,← mul_div_assoc] at t
  exact (le_div_iff₀ g.qpos).mp t

variable [DecidableEq V] {x : StarTape V C (n+1)}

theorem live (h : x ∈ typeSet V P.t) : viable x := by
  intro v
  have a := type_support P.typ (fun y => (P.rel y).2) h v
  change 0 < starLaw p (x v) at a
  unfold starLaw at a
  split at a
  · assumption
  · simp at a

theorem port_type (φ : E × Bool ≃ V × Fin (n+1)) (h : x ∈ typeSet V P.t) :
    Typical (E × Bool) P.ports (histogram (tapePort x ∘ φ)) := by
  have e : histogram (tapePort x ∘ φ) = joinedCounts wordLabel (histogram x) :=
    hist_join wordLabel x φ
  rw [e,(mem_filter.mp h).2]
  exact P.joined

theorem cap (φ : E × Bool ≃ V × Fin (n+1)) (h : x ∈ typeSet V P.t) :
    upperPorts φ p η x := ⟨P.ports,P.port_type φ h,P.upper⟩

variable [DecidableEq E]

theorem lower (φ : E × Bool ≃ V × Fin (n+1)) (h : x ∈ typeSet V P.t) :
    (∏ i, plantedLetter C p ((tapePort x ∘ φ) i).1) ≤ q p (Fintype.card C)^Fintype.card E *
      (((Fintype.card E:ℝ)+1)^Fintype.card (Option C × Option C) *
        shuffled (tapePort x ∘ φ) (compatible Prod.swap)) :=
  reversal_lower g.letter g.qpos _ P.ports (inducedLaw wordLabel g.law)
    (P.port_type φ h) P.sym P.support P.half

end Response.Regular.StarProfile
