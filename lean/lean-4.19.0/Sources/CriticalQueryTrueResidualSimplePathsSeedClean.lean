module

public import BookSingleSurvivalOwnerLedger
public import CriticalQueryTrueResidualSimplePathsSeedHistory
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival BirthLedger OwnerLedger
open scoped Classical
noncomputable section

/-- The inert root chord, if present, belongs to the induced seed for
agreement, without belonging to the list of queried root resources. -/
def pathSeedPhysicalInduced (H : Finset Edge) (K : Finset ℕ) : Finset Edge :=
  H.filter (fun e=>e.1∈K ∧ e.2∈K)

def pathSeedClean (H : Finset Edge) (K : Finset ℕ)
    (hCanon : ∀ e∈H,e.1<e.2) : CleanState :=
  initialState (pathSeedPhysicalInduced H K) K
    (fun e he=>hCanon e (mem_filter.mp he).1)
    (fun _ he=>(mem_filter.mp he).2)

theorem path_seed_clean_agreement (H : Finset Edge) (K : Finset ℕ)
    (hCanon : ∀ e∈H,e.1<e.2) : HostAgreement H (pathSeedClean H K hCanon) := by
  intro x hx y hy hxy
  change x ∈ K at hx
  change y ∈ K at hy
  change edge x y∈H ↔ edge x y∈pathSeedPhysicalInduced H K
  rw [pathSeedPhysicalInduced,mem_filter]
  have hk : (edge x y).1∈K ∧ (edge x y).2∈K := by
    rcases le_total x y with he|he
    · simpa only [edge_of_le he] using And.intro hx hy
    · simpa only [edge_comm x y,edge_of_le he] using And.intro hy hx
  simp [hk]

theorem path_seed_clean_triangleFree (H : Finset Edge) (K : Finset ℕ)
    (hCanon : ∀ e∈H,e.1<e.2)
    (hTriple : ∀ a∈K,∀ b∈K,∀ c∈K,a<b → b<c →
      edge a b∈H → edge a c∈H → edge b c∉H) :
    TriangleFreeSeed (pathSeedClean H K hCanon) := by
  intro T hAll
  have hAB : edge T.a T.b∈pathSeedPhysicalInduced H K := hAll (by simp [faceEdges,Offer.edges,edge_of_le T.ab.le])
  have hBC : edge T.b T.c∈pathSeedPhysicalInduced H K := hAll (by simp [faceEdges,Offer.edges,edge_of_le T.bc.le])
  have hAC : edge T.a T.c∈pathSeedPhysicalInduced H K := hAll
    (by simp [faceEdges,Offer.edges,edge_of_le (T.ab.trans T.bc).le])
  have hab := mem_filter.mp hAB
  have hbc := mem_filter.mp hBC
  have hac := mem_filter.mp hAC
  rw [edge_of_le T.ab.le] at hab
  rw [edge_of_le T.bc.le] at hbc
  rw [edge_of_le (T.ab.trans T.bc).le] at hac
  exact hTriple T.a hab.2.1 T.b hab.2.2 T.c hbc.2.2 T.ab T.bc
    (by simpa only [edge_of_le T.ab.le] using hab.1)
    (by simpa only [edge_of_le (T.ab.trans T.bc).le] using hac.1)
    (by simpa only [edge_of_le T.bc.le] using hbc.1)

open CriticalQuery.FixedSample

theorem path_seed_actual_quad_initial (H : Finset Edge)
    (hCanon : ∀ e∈H,e.1<e.2)
    {V : Type*} (G : SimpleGraph V) (x z : V) (q : V×V) (label : V→ℕ)
    (hTruth : ∀ a b : V,G.Adj a b↔edge (label a) (label b)∈H)
    (hA : ¬G.Adj x q.1) (hB : ¬G.Adj z q.2) :
    let K := (univ : Finset (Fin 4)).image (fun i=>label (residualSeedQuad x z q i))
    HostAgreement H (pathSeedClean H K hCanon) ∧
      TriangleFreeSeed (pathSeedClean H K hCanon) := by
  dsimp only
  refine ⟨path_seed_clean_agreement _ _ _,path_seed_clean_triangleFree _ _ _ ?_⟩
  intro a ha b hb c hc hab hbc he₁ he₂ he₃
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  exact residual_seedQuad_triangleFree G x z q hA hB i j k
    ((hTruth _ _).mpr he₁) ((hTruth _ _).mpr he₂) ((hTruth _ _).mpr he₃)

end
end JSP960.TerminalDegreeAdaptive

