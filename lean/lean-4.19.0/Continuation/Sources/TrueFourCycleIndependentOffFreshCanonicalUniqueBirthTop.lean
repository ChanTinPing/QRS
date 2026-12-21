module

public import TrueFourCycleIndependentOffFreshAdmittedPathImage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def OffFreshUniqueBirthTops (S : DegreeGateCoverChart) : Prop :=
  Set.InjOn Offer.c (↑S.roster : Set Offer)

theorem off_fresh_unique_birth_tops_start (a b : ℕ) (t : Offer) :
    OffFreshUniqueBirthTops (degreeGateCoverStart a b t) := by
  intro q hq
  simp [degreeGateCoverStart] at hq

theorem off_fresh_unique_birth_tops_born
    (S : DegreeGateCoverChart) (hS : OffFreshUniqueBirthTops S)
    (e : Edge) (he : e∈S.graph) (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer S e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update S.φ S.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈S.roster,e∈t.edges → S.physical t≠T) :
    OffFreshUniqueBirthTops (degreeGateCoverBirth S e he w T hLabel hUnused) := by
  intro x hx y hy hxy
  change x∈insert (degreeGateSyntheticOffer S e he) S.roster at hx
  change y∈insert (degreeGateSyntheticOffer S e he) S.roster at hy
  rcases Finset.mem_insert.mp hx with rfl|hOldX <;>
    rcases Finset.mem_insert.mp hy with rfl|hOldY
  · rfl
  · have hY := degree_gate_offer_top_bound S y hOldY
    change S.next=y.c at hxy
    exact (hY.ne hxy.symm).elim
  · have hX := degree_gate_offer_top_bound S x hOldX
    change x.c=S.next at hxy
    exact (hX.ne hxy).elim
  · exact hS hOldX hOldY hxy

theorem off_fresh_unique_birth_tops_ensure
    (S : DegreeGateCoverChart) (hS : OffFreshUniqueBirthTops S) (e : Edge) (t : Offer) :
    OffFreshUniqueBirthTops (degreeGateEnsure S e t) := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · exact off_fresh_unique_birth_tops_born S hS _ _ _ _ _ _
      · exact hS
    · exact hS
  · exact hS

theorem off_fresh_unique_birth_tops_fill (A : List (Edge×Offer))
    (S : DegreeGateCoverChart) (hS : OffFreshUniqueBirthTops S) :
    OffFreshUniqueBirthTops (degreeGateFill A S) := by
  induction A generalizing S with
  | nil => exact hS
  | cons t A ih => exact ih _ (off_fresh_unique_birth_tops_ensure S hS t.1 t.2)

theorem off_fresh_unique_birth_tops_layers (T : Finset Offer)
    (S : DegreeGateCoverChart) (hS : OffFreshUniqueBirthTops S) (j : ℕ) :
    OffFreshUniqueBirthTops (degreeGateLayers T S j) := by
  induction j with
  | zero => exact hS
  | succ j ih => exact off_fresh_unique_birth_tops_fill _ _ ih

#print axioms off_fresh_unique_birth_tops_layers
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
