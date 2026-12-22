module

-- Source only. Sum short debt over real final spokes without a second star-size cost.
public import TrueFourCycleAdjacentOpenRetainedKernelDebt
public import TrueFourCycleAdjacentOpenFreeEndpointWord
public import TrueFourCycleAdjacentOpenTrimScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory Set JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section
local instance (g : Graph) (v : GraphVertex g) (D : ℝ) (L a b : ℕ) :
    Fintype (AdjacentAnchoredPhysicalWord g v D L a b) := by
  unfold AdjacentAnchoredPhysicalWord AdjacentOpenRealWord
  exact Fintype.ofFinite _

abbrev AdjacentOpenStarWord (g : Graph) (v : GraphVertex g) (L : ℕ) :=
  Fin (L+1)→effectivePhysicalSpoke g v

def adjacentOpenPhysicalChord {g : Graph} {v : GraphVertex g} {L : ℕ}
    (x : AdjacentOpenStarWord g v L) : Prop :=
  ∃ i j : Fin (L+1), i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧
    edge (offEndpoint v.val (x i).val.val) (offEndpoint v.val (x j).val.val)∈g.toFinset

theorem adjacent_open_physical_word_sum_le_ambient
    (g : Graph) (v : GraphVertex g) {D : ℝ} {L a c : ℕ} (hD : D≠0)
    (hc : ∀ e∈g.toFinset,e.1<e.2)
    (R : AdjacentOpenStarWord g v L→ℝ) (hR : ∀ x,0≤R x) :
    (∑ x : AdjacentAnchoredPhysicalWord g v D L a c,R x.val.val) ≤
      ∑ x : AdjacentEndpointFunctions g v L a c,R x.val := by
  let I := AdjacentEndpointFunctions g v L a c
  let E := adjacentKeptEndpointEquiv (L:=L) (a:=a) (c:=c) g v hD hc
  have hE : (∑ x : AdjacentAnchoredPhysicalWord g v D L a c,R x.val.val) =
      ∑ x : {x : I // adjacentEndpointKeep x},R x.val.val := by
    exact Equiv.sum_comp E (fun x : {x : I // adjacentEndpointKeep x}=>R x.val.val)
  rw [hE]
  have hS := Fintype.sum_subtype_add_sum_subtype (@adjacentEndpointKeep g v L a c)
    (fun x : I=>R x.val)
  have hPos : 0≤∑ x : {x : I // ¬adjacentEndpointKeep x},R x.val.val :=
    sum_nonneg fun x _=>hR x.val.val
  exact (le_add_of_nonneg_right hPos).trans_eq hS

set_option maxHeartbeats 5500000 in
/-- Pointwise native trim may first demand its actual final spoke.
The sum of its errors and the three other discarded pieces is then
priced on ordinary words with just ONE real starting spoke. -/
theorem adjacent_open_retained_row_debt
    (g : Graph) (v : GraphVertex g) {D : ℝ} (hD : D≠0)
    (hc : ∀ e∈g.toFinset,e.1<e.2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (s t : ℝ) (S : Finset ℕ) (hS : ∀ L∈S,0<L)
    (a : effectivePhysicalSpoke g v) (Keep : effectivePhysicalSpoke g v→Prop)
    (A : ∀ (b : effectivePhysicalSpoke g v) L,
      AdjacentAnchoredPhysicalWord g v D L (offEndpoint v.val a.val.val)
        (offEndpoint v.val b.val.val)→ℝ)
    (Y R : ∀ L,AdjacentOpenStarWord g v L→ℝ)
    (hY : ∀ L x,0≤Y L x) (hR : ∀ L x,0≤R L x) :
    let ν (L : ℕ) (x : AdjacentOpenStarWord g v L) := effectiveLabelPathLifetimes x
      (fun e=>law e.val) (effectiveProxyFullRimLaw g v law)
    let μ (L : ℕ) := fun _ : Fin L=>clockMeasure
    let V (L : ℕ) (x : AdjacentOpenStarWord g v L) := effectiveProxySignedSpokePiece (μ L) (ν L x) t s
    let J (L : ℕ) (x : AdjacentOpenStarWord g v L) := effectiveProxySignedFacePiece (μ L) (ν L x) t s
    let H (L : ℕ) (x : AdjacentOpenStarWord g v L) :=
      ((V L x 0+V L x (Fin.last L))+
        (∑ j : Fin (L-1),V L x ⟨j.val+1,by have := j.isLt;omega⟩)+
        (∑ j : Fin L,J L x j))
    let C (L : ℕ) (x : AdjacentOpenStarWord g v L) :=
      effectiveProxySignedIndepOverlap (μ L) (ν L x) t s
    let Q (L : ℕ) (x : AdjacentOpenStarWord g v L) :=
      R L x+(if ¬Function.Injective x then Y L x else 0)+
        (if Function.Injective x ∧ adjacentOpenPhysicalChord x then Y L x else 0)+|C L x|
    (∀ L∈S,∀ x,|adjacentOpenPathCovariance (ν L x) t s|≤Y L x) →
    (∀ b,Keep b→∀ L∈S,∀ x,|A b L x-adjacentOpenPathCovariance (ν L x.val.val) t s|≤R L x.val.val) →
    (∑ b : effectivePhysicalSpoke g v,if Keep b then
      |(∑ L∈S,∑ x,A b L x)-(∑ L∈S,
        ∑ x : AdjacentEndpointFunctions g v L (offEndpoint v.val a.val.val) (offEndpoint v.val b.val.val),
          H L x.val)| else 0)≤∑ L∈S,∑ w : Fin L→effectivePhysicalSpoke g v,Q L (Fin.cons a w) := by
  intro ν μ V J H C Q hCov hTrim
  let I (b : effectivePhysicalSpoke g v) (L : ℕ) :=
    AdjacentEndpointFunctions g v L (offEndpoint v.val a.val.val) (offEndpoint v.val b.val.val)
  have hQ (L : ℕ) (x : AdjacentOpenStarWord g v L) : 0≤Q L x := by
    unfold Q
    exact add_nonneg (add_nonneg (add_nonneg (hR L x)
      (ite_nonneg (hY L x) le_rfl)) (ite_nonneg (hY L x) le_rfl)) (abs_nonneg _)
  have hEach (b : effectivePhysicalSpoke g v) (hb : Keep b) :
      |(∑ L∈S,∑ x,A b L x)-(∑ L∈S,∑ x : I b L,H L x.val)|≤
        ∑ L∈S,∑ x : I b L,Q L x.val := by
    have hSeed := adjacent_open_exact_retained_kernel_debt g v hD hc law t s S hS
      (A b) (fun L x=>R L x.val.val) (fun L (x : I b L)=>Y L x.val)
      (fun L x=>hY L x.val) (fun L hL x=>hTrim b hb L hL x)
      (fun L hL x=>hCov L hL x.val)
    dsimp only at hSeed
    refine hSeed.trans ?_
    have hR' : (∑ L∈S,∑ x : AdjacentAnchoredPhysicalWord g v D L
        (offEndpoint v.val a.val.val) (offEndpoint v.val b.val.val),R L x.val.val)≤
        ∑ L∈S,∑ x : I b L,R L x.val :=

      sum_le_sum fun L _=>adjacent_open_physical_word_sum_le_ambient g v hD hc (R L) (hR L)
    have hh₁ (L : ℕ) (x : I b L) : adjacentEndpointProperChord x ↔
        adjacentOpenPhysicalChord x.val := Iff.rfl
    simp_rw [hh₁]
    simp only [Q,sum_add_distrib]
    exact add_le_add (add_le_add (add_le_add hR' le_rfl) le_rfl) le_rfl
  have hGuard (b : effectivePhysicalSpoke g v) :
      (if Keep b then |(∑ L∈S,∑ x,A b L x)-(∑ L∈S,∑ x : I b L,H L x.val)| else 0)≤
      ∑ L∈S,if Keep b then (∑ x : I b L,Q L x.val) else 0 := by
    by_cases hb : Keep b
    · simpa only [ite_eq_left hb] using hEach b hb
    · simp only [ite_eq_right hb,sum_const_zero,le_refl]
  refine (sum_le_sum fun b _=>hGuard b).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro L _
  change (∑ b : effectivePhysicalSpoke g v,if Keep b then
      (∑ x : I b L,Q L x.val) else 0)≤_
  refine le_of_eq_of_le (adjacent_physical_free_arrival_sum g v hc a Keep (Q L)) ?_
  apply sum_le_sum
  intro x _
  by_cases hx : Keep (effectiveWalkTarget a x)
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]
    exact hQ L (Fin.cons a x)

#print axioms adjacent_open_retained_row_debt
end
end JSP960.TrueFourCycle
