module

public import BookSingleSurvivalLongBin
public import BookSingleSurvivalScaffoldClosure
@[expose] public section

/-!
# An old label on a genuine entered ancestry

Restrict the legal route roster by the **terminal birth** and any other
deterministic shape constraints (e.g. injectivity of the retained
labels). This restriction is on words, not conditioning on topology
after observing the clocks. The sharp ordered-path factor still holds.
-/
namespace JSP960.TerminalDegreeAdaptive
open MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival
open Catalog Visits Eager Replay PriorCompetition RareCover PathLayout LayoutDegrees
open PreparedWitness PreparedCalibration BlockAssembly ConcreteBlocks FirstKeep
open ContinuousConditioning WitnessTilt FixedCodeMass OffPathTiming OffPathEnvelope LongBin
open ScaffoldClosure
open scoped List ENNReal BigOperators

noncomputable section
variable {R : Type*} [Fintype R] [DecidableEq R] {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address R g os L) := Classical.decEq _
local instance (X : Layout R os L) (f : R→Finset (HostEdge g)) :
  Fintype (Opps X f) := Fintype.ofFinite _
local instance (X : Layout R os L) (f : R→Finset (HostEdge g)) :
  DecidableEq (Opps X f) := Classical.decEq _

/-- These route codes end at the actual entered old label, never at an
eager candidate that was merely read and discarded. -/
def degreeMarkedRoutes (c : Call R g os L) (w d : ℕ)
    (keep : List (OfferType os)→Prop) [DecidablePred keep] :
    Finset (List (OfferType os)) := by
  classical
  exact (routes c d).filter
    (fun p=>keep p ∧ ∃ o,(ancestryAddresses c p).getLast?=some o ∧ BornOver o w)

omit [Fintype R] [DecidableEq R] in
theorem actual_degree_marked_word_covers
    (c : Call R g os L) (fuel : ℕ) (t : ℝ) (get : Address R g os L→ℝ)
    (o : Address R g os L) (w : ℕ) (hEntry : .enter o ∈ (canonicalVisits c fuel t get).1)
    (hw : BornOver o w) :
    ∃ d, 0<d ∧ d≤fuel ∧ ∃ p ∈ degreeMarkedRoutes c w d (fun _=>True),
      pathConditions get fuel c t p := by
  classical
  obtain ⟨p,hn,hf,hl,_,hc⟩:=actual_path_with_competitor_losses c fuel t get o hEntry
  refine ⟨p.length,List.length_pos_iff.mpr hn,hf,p,?_,hc⟩
  exact Finset.mem_filter.mpr ⟨actual_route _ _ _ _ _ hc,trivial,o,hl,hw⟩

theorem degree_marked_bucket_mass
    (r : R) (focus : R→Finset (HostEdge g)) (tags : List R)
    (fuel : ℕ) (hCap : fuel≤L+1) (t cutoff : ℝ) {D : ℝ} (hD : 0<D)
    (w d : ℕ) (hd : d≤L+1)
    (keep : List (OfferType os)→Prop) [DecidablePred keep]
    (hCal : ∀ p∈degreeMarkedRoutes (rootCall (L:=L) r (focus r)) w d keep,
      ∀ hp : p.length≤L+1,SiteCalibrated (singleLayout r p hp) focus D fuel)
    (hKeep : ∀ i : Owner R os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    afterAll (fun i : Owner R os=>law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff)
      {x | (∀ o : Address R g os L, flatten firstBlock x o∈Icc (0:ℝ) 1) ∧
        ∃ p∈degreeMarkedRoutes (rootCall (L:=L) r (focus r)) w d keep,
          pathConditions (flatten firstBlock x) fuel (rootCall r (focus r)) t p} ≤
      ((degreeMarkedRoutes (rootCall (L:=L) r (focus r)) w d keep).card : ℝ≥0∞) *
        (timingBound D (localK D d) 0 d 0 / (ENNReal.ofReal ((3:ℝ)/4))^2) := by
  classical
  let N := degreeMarkedRoutes (rootCall (L:=L) r (focus r)) w d keep
  let ν := afterAll (fun i : Owner R os=>law (g:=g) (L:=L) i) (blockKeep tags focus (fuel-1) cutoff)
  have hLen (p : {p // p∈N}) : p.1.length=d :=
    route_length _ _ _ (Finset.mem_filter.mp p.2).1
  let X (p : {p // p∈N}) := singleLayout r p.1 ((hLen p).trans_le hd)
  let E (p : {p // p∈N}) := (Shape.conditioningWitness (prepared (X p) focus fuel hCap)).event
  let C := timingBound D (localK D d) 0 d 0 / (ENNReal.ofReal ((3:ℝ)/4))^2
  have hOne (p : {p // p∈N}) : ν (E p)≤C := by
    have hp := (Finset.mem_filter.mp p.2).1
    have hlegal := single_layout_legal r focus d p.1 ((hLen p).trans_le hd) hp
    have hh := positive_prepared_code_mass (X p) focus tags fuel hCap cutoff hD hlegal
      (hCal p.1 p.2 _) hKeep
    simpa [X,singleLayout,Layout.lenStem,Layout.lenLeft,Layout.lenRight,hLen p,ν,E,C] using hh
  have hCover :
      {x | (∀ o : Address R g os L, flatten firstBlock x o∈Icc (0:ℝ) 1) ∧
        ∃ p∈N,pathConditions (flatten firstBlock x) fuel (rootCall r (focus r)) t p}⊆⋃ p,E p := by
    intro x hx
    obtain ⟨hu,p,hp,hWord⟩:=hx
    let z : {p // p∈N}:=⟨p,hp⟩
    refine Set.mem_iUnion.mpr ⟨z,?_⟩
    change x∈(Shape.conditioningWitness (prepared (X z) focus fuel hCap)).event
    rw [Shape.witness_eq]
    change flatten firstBlock x∈Shape.needs (prepared (X z) focus fuel hCap)
    apply paths_imply_prepared_needs (X z) focus fuel hCap _ t t hWord
    · change pathConditions _ fuel (rootCall r (focus r)) t []
      cases fuel <;> trivial
    · intro j
      exact hu _
  change ν _≤(N.card:ℝ≥0∞)*C
  calc
    _≤ν (⋃ p,E p) := measure_mono hCover
    _≤∑' p,ν (E p) := measure_iUnion_le E
    _=∑ p : {p // p∈N},ν (E p) := tsum_fintype _
    _≤∑ _p : {p // p∈N},C := Finset.sum_le_sum (fun p _=>hOne p)
    _=_ := by simp [nsmul_eq_mul]

#print axioms actual_degree_marked_word_covers
#print axioms degree_marked_bucket_mass
end
end JSP960.TerminalDegreeAdaptive
