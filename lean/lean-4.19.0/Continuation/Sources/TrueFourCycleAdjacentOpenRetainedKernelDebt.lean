module

-- Source only. Keep both signed interiors and both boundary terms;
-- pay short trim, repeat/chord extension, and duplicated products separately.
public import TrueFourCycleAdjacentOpenPhysicalWordDiscard
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCovariancePieces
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

/-- One fixed endpoint fibre, one real common law. Artificial repeat
words get a product field only after the genuine word embedding has
been fixed; their positive correction is paid explicitly. -/
theorem adjacent_open_exact_retained_kernel_debt
    (g : Graph) (u : GraphVertex g) {D : ℝ} {a b : ℕ}
    (hD : D≠0) (hG : ∀ e∈g.toFinset,e.1<e.2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (t s : ℝ) (S : Finset ℕ) (hS : ∀ L∈S,0<L)
    (A : ∀ L,AdjacentAnchoredPhysicalWord g u D L a b→ℝ)
    (T : ∀ L,AdjacentAnchoredPhysicalWord g u D L a b→ℝ)
    (P : ∀ L,AdjacentEndpointFunctions g u L a b→ℝ)
    (hP : ∀ L x,0≤P L x) :
    let I (L : ℕ) := AdjacentEndpointFunctions g u L a b
    let ν (L : ℕ) (w : I L) :=
      effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
    let μ (L : ℕ) := fun _ : Fin L=>clockMeasure
    let F (L : ℕ) (w : I L) := adjacentOpenPathCovariance (ν L w) t s
    let V (L : ℕ) (w : I L) := effectiveProxySignedSpokePiece (μ L) (ν L w) t s
    let J (L : ℕ) (w : I L) := effectiveProxySignedFacePiece (μ L) (ν L w) t s
    let H (L : ℕ) (w : I L) :=
      ((V L w 0+V L w (Fin.last L))+
        (∑ j : Fin (L-1),V L w ⟨j.val+1,by have := j.isLt;omega⟩)+
        (∑ j : Fin L,J L w j))
    let C (L : ℕ) (w : I L) := effectiveProxySignedIndepOverlap (μ L) (ν L w) t s
    (∀ L∈S,∀ x,|A L x-F L (adjacentAnchoredPhysicalToEndpoint x)|≤T L x) →
    (∀ L∈S,∀ w,|F L w|≤P L w) →
    |(∑ L∈S,∑ x,A L x)-(∑ L∈S,∑ w,H L w)|≤
      (∑ L∈S,∑ x,T L x)+
      (∑ L∈S,∑ x : I L,if ¬Function.Injective x.val then P L x else 0)+
      (∑ L∈S,∑ x : I L,if Function.Injective x.val ∧ adjacentEndpointProperChord x
        then P L x else 0)+
      (∑ L∈S,∑ x : I L,|C L x|) := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro I ν μ F V J H C hT hCov
  let B (L : ℕ) := ∑ x : AdjacentAnchoredPhysicalWord g u D L a b,
    F L (adjacentAnchoredPhysicalToEndpoint x)
  let R (L : ℕ) := ∑ x : I L,if ¬Function.Injective x.val then P L x else 0
  let Y (L : ℕ) := ∑ x : I L,if Function.Injective x.val ∧ adjacentEndpointProperChord x then P L x else 0
  have hOne (L : ℕ) (hL : L∈S) :
      |(∑ x,A L x)-B L|≤∑ x,T L x := by
    unfold B
    rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _=>hT L hL x)
  have hTwo (L : ℕ) (hL : L∈S) :
      |B L-(∑ x : I L,F L x)|≤R L+Y L :=
    adjacent_open_physical_word_discard g u hD hG law t s (P L) (hP L) (hCov L hL)
  have hExact (L : ℕ) (hL : L∈S) (w : I L) :
      F L w=H L w-C L w := by
    letI : ∀ j,IsProbabilityMeasure (ν L w j) := by
      intro i
      cases i
      · exact inferInstance
      · exact inferInstance
    exact effective_proxy_signed_covariance_pieces (hS L hL) (μ L) (ν L w) t s
  have hThree (L : ℕ) (hL : L∈S) :
      |(∑ x : I L,F L x)-(∑ x : I L,H L x)|≤∑ x : I L,|C L x| := by
    simp only [hExact L hL,sum_sub_distrib,show ∀ s t : ℝ,s-t-s = -t by intros;ring,abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hEach (L : ℕ) (hL : L∈S) :
      |(∑ x,A L x)-(∑ w,H L w)|≤
        (∑ x,T L x)+R L+Y L+(∑ w : I L,|C L w|) := by
    let A₀ := ∑ x,A L x
    let A₁ := B L
    let A₂ := ∑ w : I L,F L w
    let A₃ := ∑ w : I L,H L w
    change |A₀-A₃|≤_
    have hh := abs_sub_le A₀ A₁ A₃
    have hh' := abs_sub_le A₁ A₂ A₃
    linarith only [hh,hh',hOne L hL,hTwo L hL,hThree L hL]
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hEach).trans_eq ?_)
  simp only [sum_add_distrib,R,Y]

#print axioms adjacent_open_exact_retained_kernel_debt
end
end JSP960.TrueFourCycle
