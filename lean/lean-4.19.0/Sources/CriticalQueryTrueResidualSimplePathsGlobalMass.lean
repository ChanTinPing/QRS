module

public import CriticalQueryTrueResidualSimplePathsLayerEvent
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {Root : Type u} [Fintype Root] {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

abbrev P3MassLayer (Root : Type*) (fuel : ℕ) :=
  (Root×Root)×Fin (fuel+1)×Fin (fuel+1)×Fin (fuel+1)

theorem p3_actual_layout_cover_mass
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (focus : (Fin n×Fin n)→Root→Finset (HostEdge g)) 
    (fuel : ℕ) (hFuel : fuel≤L+1) (t : ℝ) (S : Finset (Fin n×Fin n)) (z x : Fin n)
    (σ D : ℝ) (s₀ : ℕ)
    (hReg : ∀ q∈S,∀ r,Regular (physicalCall (p3LayerCall (L:=L) (os:=os) focus r q)))
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (hM2 : (M:ℝ)≤2*D) (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hD : 1≤D) (hS₀ : 4≤s₀)
    (hDen : (n:ℝ)^2*(t4CutP n)^3/2≤(S.card:ℝ))
    (hSite : ∀ q∈S,∀ X : Layout Root os L,
      (∃ get : Address Root g os L→ℝ,
        pathConditions get fuel (rootCall X.r (focus q X.r)) t (X.stem++X.left) ∧
        pathConditions get fuel (rootCall X.s (focus q X.s)) t (X.stem++X.right)) →
      SiteCalibrated X (focus q) D fuel)
    (E : (Fin n×Fin n)→Set (Address Root g os L→ℝ))
    (hCover : ∀ q∈S,∀ get∈E q,
      ∃ j : P3MassLayer Root fuel,get∈p3ExactLayerEvent focus fuel t S j.1.1 j.1.2 z x σ D s₀
        j.2.1.val j.2.2.1.val j.2.2.2.val q) :
    let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
    (∑ q∈S,(μ (E q)).toReal)/(S.card:ℝ)≤
      (Fintype.card Root:ℝ)^2*(36*p3AbortConstant s₀*(n:ℝ)^σ*(2*t4CutP n+(D^s₀)⁻¹)*(scale D)^27) := by
  classical
  dsimp only
  let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
  let B (q : Fin n×Fin n) (j : P3MassLayer Root fuel) :=
    p3ExactLayerEvent (L:=L) (os:=os) focus fuel t S j.1.1 j.1.2 z x σ D s₀
      j.2.1.val j.2.2.1.val j.2.2.2.val q
  let Z (j : P3MassLayer Root fuel) := (∑ q∈S,(μ (B q j)).toReal)/(S.card:ℝ)
  have hA (q : Fin n×Fin n) (hq : q∈S) :
      (μ (E q)).toReal≤∑ j : P3MassLayer Root fuel,(μ (B q j)).toReal := by
    exact degree_measure_cover_real μ univ (E q) (B q) (by
      intro get hg
      obtain ⟨i,hi⟩:=hCover q hq get hg
      exact mem_iUnion.mpr ⟨⟨i,mem_univ _⟩,hi⟩)
  have hB (r s : Root) : (∑ a : Fin (fuel+1),∑ b : Fin (fuel+1),∑ c : Fin (fuel+1),Z ((r,s),a,b,c))≤
      36*p3AbortConstant s₀*(n:ℝ)^σ*(2*t4CutP n+(D^s₀)⁻¹)*(scale D)^27 := by
    let Z' (a b c : ℕ) :=
      (∑ q∈S,(μ (p3ExactLayerEvent (os:=os) (L:=L) focus fuel t S r s z x σ D s₀ a b c q)).toReal)/(S.card:ℝ)
    change (∑ a : Fin (fuel+1),∑ b : Fin (fuel+1),∑ c : Fin (fuel+1), Z' a b c)≤_
    have he : (∑ a : Fin (fuel+1),∑ b : Fin (fuel+1),∑ c : Fin (fuel+1),Z' a b c)=
      ∑ a∈range (fuel+1),∑ b∈range (fuel+1),∑ c∈range (fuel+1),Z' a b c := by
      calc
        _ = ∑ a : Fin (fuel+1),∑ b : Fin (fuel+1),∑ c∈range (fuel+1),Z' a b c := by
          exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>Fin.sum_univ_eq_sum_range (Z' a b) _
        _ = ∑ a : Fin (fuel+1),∑ b∈range (fuel+1),∑ c∈range (fuel+1),Z' a b c := by
          exact sum_congr rfl fun a _=>Fin.sum_univ_eq_sum_range (fun b=>∑ c∈range (fuel+1),Z' a b c) _
        _ = _ := Fin.sum_univ_eq_sum_range (fun a=>∑ b∈range (fuel+1),∑ c∈range (fuel+1),Z' a b c) _
    rw [he]
    apply p3_factorial_budget_frozen_boundaries (range (fuel+1)) (range (fuel+1)) (range (fuel+1))
      n s₀ (σ:=σ) (K:=p3AbortConstant s₀) hn hp hD (by unfold p3AbortConstant; positivity) Z'
    intro a _ b _ c _
    exact p3_exact_layer_average_bound hw M hM focus r s fuel hFuel t S z x σ D s₀ a b c
      hReg hRange hM2 hn hp hD hS₀ hDen hSite
  have hV : (∑ q∈S,(μ (E q)).toReal)/(S.card:ℝ)≤∑ j : P3MassLayer Root fuel,Z j := by
    calc
      _≤(∑ q∈S,∑ j : P3MassLayer Root fuel,(μ (B q j)).toReal)/(S.card:ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hA) (by positivity)
      _=_ := by rw [Finset.sum_comm,Finset.sum_div]
  refine hV.trans ?_
  simp only [P3MassLayer,Fintype.sum_prod_type]
  calc
    _≤∑ _r : Root,∑ _s : Root,36*p3AbortConstant s₀*(n:ℝ)^σ*(2*t4CutP n+(D^s₀)⁻¹)*(scale D)^27 :=
      sum_le_sum fun r _=>sum_le_sum fun s _=>hB r s
    _=_ := by simp only [sum_const,nsmul_eq_mul,card_univ]; ring

end
end JSP960.TerminalDegreeAdaptive.ManySpines

#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_actual_layout_cover_mass
