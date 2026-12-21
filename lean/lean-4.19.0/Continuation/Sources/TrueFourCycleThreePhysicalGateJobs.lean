module

public import TrueFourCycleMixedBraceChronology
public import BookSingleSurvivalCatalog
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog
noncomputable section
variable {g : Graph} {os : List Offer} {L : ℕ}

/-- All jobs read ONE physical tape. Tag separates addresses, not physical clocks. -/
def threePhysicalGateJobs
    (τ : OfferType os → ℝ) (e f d : HostEdge g) (s : ℝ) :
    List (MixedJob (Address (Fin 3) g os L) (Call (Fin 3) g os L) ℝ) :=
  [⟨τ ∘ Prod.snd,rootCall 0 {e},1⟩,
   ⟨τ ∘ Prod.snd,rootCall 1 {f},s⟩,
   ⟨τ ∘ Prod.snd,rootCall 2 {d},s⟩]

theorem threePhysicalGateJobs_tags
    (τ : OfferType os → ℝ) (e f d : HostEdge g) (s : ℝ) :
    ((threePhysicalGateJobs (L:=L) τ e f d s).map (fun J=>J.root.root)).Nodup := by
  simp [threePhysicalGateJobs,rootCall]

/-- Keep every LIVE rim of the requested configuration, not just the query face.
No restriction on other live chords is imposed by this seed definition. -/
def threePhysicalGateSeed (g : Graph) (rims : Finset Edge) (diagonal : Edge) : Finset Edge :=
  insert diagonal (rims ∩ g.toFinset)


theorem threePhysicalGateSeed_charge (rims : Finset Edge) (diagonal : Edge)
    (hDiag : diagonal ∉ rims) :
    (threePhysicalGateSeed g rims diagonal).card = (rims ∩ g.toFinset).card + 1 := by
  apply Finset.card_insert_of_not_mem
  exact fun h=>hDiag (Finset.mem_inter.mp h).1

theorem threePhysicalGateSeed_inHost (rims : Finset Edge) (diagonal : Edge)
    (hDiag : diagonal ∈ g.toFinset) :
    threePhysicalGateSeed g rims diagonal ⊆ g.toFinset := by
  intro e he
  rcases Finset.mem_insert.mp he with he | he
  · exact he.symm ▸ hDiag
  · exact (Finset.mem_inter.mp he).2

end
end JSP960.TrueFourCycle
