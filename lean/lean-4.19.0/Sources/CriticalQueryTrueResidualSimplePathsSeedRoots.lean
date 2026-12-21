module

public import CriticalQueryTrueResidualSimplePathsSeedClean
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset SimpleGraph JSP960.BookJointSurvival
open JSP960.BookSingleSurvival BirthLedger OwnerLedger
open JSP960.TerminalInvariants RemovalProcess
open CriticalQuery.FixedSample
open scoped Classical
noncomputable section

def pathSeedRoot (z u v x : ℕ) : Fin 3→Edge :=
  ![JSP960.BookJointSurvival.edge z u,JSP960.BookJointSurvival.edge u v,JSP960.BookJointSurvival.edge v x]

theorem path_seed_roots_distinct (z u v x : ℕ)
    (hxu : x≠u) (hzu : z≠u) (hzv : z≠v) (huv : u≠v) (hzx : z≠x) (hvx : v≠x) :
    Function.Injective (pathSeedRoot z u v x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [pathSeedRoot,JSP960.BookJointSurvival.edge_eq_iff,eq_comm]

theorem path_seed_inert_not_queried (z u v x : ℕ)
    (hzu : z≠u) (hzv : z≠v) (hxu : x≠u) (hxv : x≠v) :
    ∀ i, pathSeedRoot z u v x i≠JSP960.BookJointSurvival.edge z x := by
  intro i
  fin_cases i <;> simp_all [pathSeedRoot,JSP960.BookJointSurvival.edge_eq_iff,eq_comm]

theorem path_seed_actual_roots_mem (H : Finset Edge)
    (hCanon : ∀ e∈H,e.1<e.2)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V) (q : V×V) (label : V→ℕ)
    (hTruth : ∀ a b : V,G.Adj a b↔JSP960.BookJointSurvival.edge (label a) (label b)∈H)
    (hq : q∈residualSimpleThreeSeedRoster G x z) :
    let K := (univ : Finset (Fin 4)).image (fun i=>label (residualSeedQuad x z q i))
    ∀ i,pathSeedRoot (label z) (label q.1) (label q.2) (label x) i∈ (pathSeedClean H K hCanon).data.seed := by
  dsimp only
  let K := (univ : Finset (Fin 4)).image (fun i=>label (residualSeedQuad x z q i))
  have h0 : label z∈K := mem_image.mpr ⟨0,mem_univ _,rfl⟩
  have h1 : label q.1∈K := mem_image.mpr ⟨1,mem_univ _,rfl⟩
  have h2 : label q.2∈K := mem_image.mpr ⟨2,mem_univ _,rfl⟩
  have h3 : label x∈K := mem_image.mpr ⟨3,mem_univ _,rfl⟩
  obtain ⟨_,_,h₁,h₂,h₃⟩ := (residual_simple_seed_membership_edges G x z q).mp hq
  have hi (a b : ℕ) (ha : a∈K) (hb : b∈K) (he : JSP960.BookJointSurvival.edge a b∈H) :
      JSP960.BookJointSurvival.edge a b∈pathSeedPhysicalInduced H K := by
    refine mem_filter.mpr ⟨he,?_⟩
    rcases le_total a b with h|h
    · simpa only [edge_of_le h] using And.intro ha hb
    · simpa only [edge_comm a b,edge_of_le h] using And.intro hb ha
  intro i
  change pathSeedRoot (label z) (label q.1) (label q.2) (label x) i∈pathSeedPhysicalInduced H K
  fin_cases i
  · exact hi _ _ h0 h1 ((hTruth _ _).mp h₁)
  · exact hi _ _ h1 h2 ((hTruth _ _).mp h₂)
  · exact hi _ _ h2 h3 ((hTruth _ _).mp h₃)

end
end JSP960.TerminalDegreeAdaptive

