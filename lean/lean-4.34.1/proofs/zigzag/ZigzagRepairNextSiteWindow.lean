module

public import ZigzagRepairNextSiteJoin
public import ZigzagPosMomLedgerTerms
public import ZigzagPosMomLedgerTypical
@[expose] public section

/-! Transfer the two sparse regimes to the exact conditional kernel
and remove the common exceptional graph event. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

variable {I : Type} [Fintype I] {δ R ε : ℝ} {x t f : ℕ}

open Filter
open scoped Topology
variable {η : ℝ} {u a : ℕ → ℕ}

theorem trial_short (h : Conditions n (c+1) η) (t : Typical G (c+1))
    (r : ShortWindow n (c+1) η ε) : TrialShort G c ε := by
  intro K x j f g m room D A B Z p q sp sq s t' hp hq ad ha hb slot cut
  refine r.result G c rfl Z A B p q sp sq hp hq ad ha hb slot cut (shortTerm A B) ?_ ?_
  · exact fun σ hs τ ht => shortTerm_small A B h t s t' σ τ hs ht x f hp.size hq.size hp.edges hq.edges
  exact fun σ hs τ ht => shortTerm_big A B h t s t' σ τ hs ht

theorem qualified_of_window (h : Conditions n b η) (t : SiteTypical G b)
    (r : ShortWindow n b η ε) (he : η ≤ ε) : Qualified G b ε := by
  obtain ⟨c,rfl⟩ : ∃ c, b = c+1 := ⟨b-1,by have := h.large; omega⟩
  exact qualified_of_short h t r.half he (trial_short h t.typical r)

theorem qualified_of_ready (h : Peak u a (4/3))
    (ready : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ᶠ i in atTop, ShortWindow (u i) (a i) η ε) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) => ¬ Qualified G (a i) ε) := by
  obtain ⟨η,hp,he,hr⟩ := ready
  refine rare.sub (site_typical_rare h (typical_rare h)) ?_
  filter_upwards [conditions_window h hp,hr] with i hi hri G hg
  exact mem_filter.mpr ⟨mem_univ _,fun t => (mem_filter.mp hg).2 (qualified_of_window hi t hri he)⟩

#print axioms qualified_of_ready
end Transition

end Response.Zigzag.Replica.FibreRepair
