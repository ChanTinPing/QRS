module

public import Response.Regular.RepairChoices
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def Applicable (src : W → V) (R : W → W → Prop) :=
  (∀ a b, src a = src b → R a b) ∧ (∀ a b, R a b → R b a)

include D in
theorem inject (app : Applicable src R) {s h : Finset Ω} (sub : s ⊆ t)
    (has : ∀ ω ∈ s, (cyclic src R U (r ω)).Nonempty)
    (step : ∀ ω ∈ s, ∀ i j, Move src R U (r ω) i j → D.sw (r ω i) j ω ∈ h) :
    (∑ ω ∈ s, (reserve src R U (r ω)).card) ≤
      ∑ ω ∈ h, (choices src R U (r ω)).card := by
  rcases s.eq_empty_or_nonempty with z|⟨o,ho⟩
  · simp [z]
  let : Nonempty W := ⟨(has o ho).choose⟩
  have ex (ω) (hω : ω ∈ s) : ∃ a : W, a ∈ cyclic src R U (r ω) := has ω hω
  choose! i pick using ex
  let f : (Σ _ : Ω, W) → (Σ _ : Ω, W × W) :=
    fun p => ⟨D.sw (r p.1 (i p.1)) p.2 p.1,(i p.1,r p.1 (i p.1))⟩
  let g : (Σ _ : Ω, W × W) → (Σ _ : Ω, W) :=
    fun p => ⟨D.sw p.2.2 (r p.1 p.2.1) p.1,r p.1 p.2.1⟩
  let A := s.sigma fun ω => reserve src R U (r ω)
  let B := h.sigma fun ω => choices src R U (r ω)
  have both (p) (hp : p ∈ A) : f p ∈ B ∧ g (f p) = p := by
    rcases p with ⟨ω,j⟩
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    have e := sub a
    have m : Move src R U (r ω) (i ω) j :=
      ⟨D.turn ω e,D.free ω e,D.stays ω e,fun _ _ => app.2 _ _,app.1,pick ω a,b⟩
    have z := m.stays _ m.im
    have eq : r (D.sw (r ω (i ω)) j ω) = switched (r ω) (i ω) j := D.action _ z j m.jm ω e
    constructor
    · refine mem_sigma.mpr ⟨step ω a _ _ m,mem_filter.mpr ⟨mem_product.mpr ⟨m.im,z⟩,?_⟩⟩
      change src (i ω) ∈ region src R U (r (D.sw (r ω (i ω)) j ω)) (src (r ω (i ω)))
      rw [eq]
      exact m.connected
    · simp only [f,g,eq,m.left,D.twice _ z _ m.jm ω]
  rw [← card_sigma,← card_sigma]
  exact card_le_card_of_injOn f (fun p hp => (both p hp).1) fun p hp q hq e =>
    (both p hp).2.symm.trans ((congrArg g e).trans (both q hq).2)

end Response.Regular.Repair
