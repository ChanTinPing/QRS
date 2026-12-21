module

public import CriticalQueryTrueResidualForestChordGuardedOrder
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- The bounded probability at each selected late read comes either
from degree times a root atom, or from ordinary codegree times a
true one-step tilted atom. -/
theorem forest_chord_physical_guarded_bound
    (C : ForestMarkedChart V X) (H : Finset X) (G : SimpleGraph X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (a : V→Option V) (L : List V) (hL : L.toFinset=T)
    (hDep : L.Pairwise (fun i j=>j≠i ∧ C.parent j≠some i ∧ a j≠some i))
    (ha : ∀ i∈T,a i≠some i)
    (d atom : ℝ) (B₁ B₂ : ℕ) (hd : 0<d) (hAtom : 0≤atom)
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hD : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hCodeg : ∀ x∈H,∀ y∈H,x≠y → (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (hNonneg : ∀ i∈T,∀ p : Option X,p.elim True (·∈H) → ∀ x∈H,0≤C.row i p x)
    (hRoot : ∀ i∈T,∀ z∈H,C.row i none z≤atom)
    (hPhysical : ∀ i∈T, ∃ M : X→ℝ,
      (∀ z∈H,(3/4:ℝ)≤M z ∧ M z≤5/4) ∧
      ∀ y∈H,∀ z∈H,C.row i (some y) z=
        forestTiltedKernel H (forestHostTransition H (forestAdjMatrix G)) M y z)
    (f : V→X) (hf : ∀ i,f i∈H) :
    forestChartIntegrate H L
      (fun g=>(L.map (fun i=>forestChordGuardedFactor C G a g i)).prod) f ≤
        (L.map (fun i=>if (a i).isSome then max ((B₁:ℝ)*atom) ((B₂:ℝ)*(5/(3*d))) else 1)).prod := by
  have hu : 0≤max ((B₁:ℝ)*atom) ((B₂:ℝ)*(5/(3*d))) :=
    (mul_nonneg (Nat.cast_nonneg _) hAtom).trans (le_max_left _ _)
  apply forest_chord_guarded_ordered_bound C H G T rank hC a _ hu L hL hDep ha hNonneg _ f hf
  intro i hi v hv x hx p hp
  cases p with
  | none =>
    exact (forest_later_clean_root_mass H G x (C.row i none) B₁ atom hAtom
      (hRoot i hi) (hD x hx)).trans (le_max_left _ _)
  | some y =>
    obtain ⟨M,hM,hRow⟩:=hPhysical i hi
    have he : (∑ z∈H.filter (forestLaterClean G (some y) x),C.row i (some y) z) =
        ∑ z∈H.filter (forestLaterClean G (some y) x),
          forestTiltedKernel H (forestHostTransition H (forestAdjMatrix G)) M y z := by
      exact sum_congr rfl (fun z hz=>hRow y hp z (mem_filter.mp hz).1)
    rw [he]
    exact (forest_later_clean_physical_mass H G x y hp B₂ d hd hMin M hM
      (hCodeg y hp x hx)).trans (le_max_right _ _)
end
end JSP960.CriticalQuery.FixedSample
