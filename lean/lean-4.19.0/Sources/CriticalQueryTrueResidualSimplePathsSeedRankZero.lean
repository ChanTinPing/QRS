module

public import CriticalQueryTrueResidualSimplePathsManyBirthFresh
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits BirthLedger OwnerLedger Chronological CanonicalDefect
open ScaffoldClosure SeedOrigin
open scoped Classical
noncomputable section

/-- An initial roster covered by its actual seed resources keeps all
its vertices at rank zero in every retained chronological snapshot. -/
theorem origin_full_seed_keeps_rank_zero (S : CleanState) (seed : Finset Edge) (U : Finset ℕ)
    (hO : Origin seed U S) (hCover : ∀ x∈U,∃ e∈seed,x=e.1 ∨ x=e.2) :
    ∀ x∈U,x∈S.known ∧ S.data.rank x=0 := by
  intro x hx
  obtain ⟨e,he,hx⟩:=hCover x hx
  have he' : e∈S.data.seed := hO.1.symm ▸ he
  have hR := S.data.seedInitial e he'
  have hK := S.ordinaryKnown e (S.data.seedOrdinary he')
  exact hx.elim (fun h=>h.symm ▸ ⟨hK.1,hR.1⟩) (fun h=>h.symm ▸ ⟨hK.2,hR.2⟩)

open CriticalQuery.FixedSample

theorem path_actual_quad_roster_covered (H : Finset Edge)
    (hCanon : ∀ e∈H,e.1<e.2)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (q : V×V) (label : V→ℕ)
    (hTruth : ∀ a b : V,G.Adj a b↔edge (label a) (label b)∈H)
    (hq : q∈residualSimpleThreeSeedRoster G x z) :
    let K := (univ : Finset (Fin 4)).image (fun i=>label (residualSeedQuad x z q i))
    let seed := pathSeedPhysicalInduced H K
    ∀ y∈K,∃ e∈seed,y=e.1 ∨ y=e.2 := by
  dsimp only
  let K := (univ : Finset (Fin 4)).image (fun i=>label (residualSeedQuad x z q i))
  let seed := pathSeedPhysicalInduced H K
  have hs := path_seed_actual_roots_mem H hCanon G x z q label hTruth hq
  have he (a b : ℕ) : a=(edge a b).1 ∨ a=(edge a b).2 := by
    rcases le_total a b with h|h
    · exact Or.inl (by simp [edge_of_le h])
    · exact Or.inr (by rw [edge_comm a b,edge_of_le h])
  have hf (a b : ℕ) : b=(edge a b).1 ∨ b=(edge a b).2 := by rw [edge_comm]; exact he b a
  intro y hy
  obtain ⟨i,_,rfl⟩:=mem_image.mp hy
  fin_cases i
  · exact ⟨pathSeedRoot _ _ _ _ 0,hs 0,he _ _⟩
  · exact ⟨pathSeedRoot _ _ _ _ 0,hs 0,hf _ _⟩
  · exact ⟨pathSeedRoot _ _ _ _ 2,hs 2,he _ _⟩
  · exact ⟨pathSeedRoot _ _ _ _ 2,hs 2,hf _ _⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

