module

-- Source-only: literal open support is the unrestricted signed endpoint sum
-- minus a positive repeat/chord bill. Missing real links cost exactly zero.
public import TrueFourCycleAdjacentOpenAnchoredWordChart
public import TrueFourCycleAdjacentOpenMissingLinkZero
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section
local instance (g : Graph) (v : GraphVertex g) (D : ℝ) (L a c : ℕ) :
    Fintype (AdjacentAnchoredPhysicalWord g v D L a c) := by
  unfold AdjacentAnchoredPhysicalWord AdjacentOpenRealWord
  exact Fintype.ofFinite _

abbrev AdjacentEndpointFunctions (g : Graph) (v : GraphVertex g) (L a c : ℕ) :=
  {x : Fin (L+1)→effectivePhysicalSpoke g v //
    offEndpoint v.val (x 0).val.val=a ∧ offEndpoint v.val (x (Fin.last L)).val.val=c}

def adjacentEndpointProperChord {g : Graph} {v : GraphVertex g} {L a c : ℕ}
    (x : AdjacentEndpointFunctions g v L a c) : Prop :=
  ∃ i j : Fin (L+1), i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧
    edge (offEndpoint v.val (x.val i).val.val)
      (offEndpoint v.val (x.val j).val.val)∈g.toFinset

def adjacentEndpointNoRim {g : Graph} {v : GraphVertex g} {L a c : ℕ}
    (x : AdjacentEndpointFunctions g v L a c) : Prop :=
  ∃ j : Fin L,edge (offEndpoint v.val (x.val j.castSucc).val.val)
    (offEndpoint v.val (x.val j.succ).val.val)∉g.toFinset

def adjacentEndpointKeep {g : Graph} {v : GraphVertex g} {L a c : ℕ}
    (x : AdjacentEndpointFunctions g v L a c) : Prop :=
  Function.Injective x.val ∧ ¬adjacentEndpointProperChord x ∧ ¬adjacentEndpointNoRim x

def adjacentAnchoredPhysicalToEndpoint {g : Graph} {v : GraphVertex g}
    {D : ℝ} {L a c : ℕ} (x : AdjacentAnchoredPhysicalWord g v D L a c) :
    AdjacentEndpointFunctions g v L a c :=
  ⟨x.val.val,x.property.1,x.property.2.1⟩

/-- Extend only the analytic word sum, keeping the endpoint order fixed.
The forbidden chord excludes the nominal missing closing edge. -/
def adjacentKeptEndpointEquiv (g : Graph) (v : GraphVertex g) {D : ℝ} {L a c : ℕ}
    (hD : D≠0) (hc : ∀ e∈g.toFinset,e.1<e.2) :
    AdjacentAnchoredPhysicalWord g v D L a c ≃
      {x : AdjacentEndpointFunctions g v L a c // adjacentEndpointKeep x} where
  toFun x := by
    let y := adjacentAnchoredPhysicalToEndpoint x
    refine ⟨y,x.val.val.injective,?_,?_⟩
    · rintro ⟨i,j,hij,hEnds,hEdge⟩
      exact x.property.2.2 i j hij hEnds hEdge
    · rintro ⟨j,hMiss⟩
      have hLink := x.val.property j
      unfold effectivePhysicalLink at hLink
      rw [ite_eq_right (fun h=>hMiss h.2)] at hLink
      exact hLink rfl
  invFun y := by
    let x : Fin (L+1)↪effectivePhysicalSpoke g v := ⟨y.val.val,y.property.1⟩
    refine ⟨⟨x,?_⟩,y.val.property.1,y.val.property.2,?_⟩
    · intro j
      have hDistinct : j.castSucc≠j.succ := by
        intro h
        have hV : j.val=j.val+1 := congrArg Fin.val h
        omega
      have hOff :
          offEndpoint v.val (x j.castSucc).val.val ≠ offEndpoint v.val (x j.succ).val.val :=
        fun h=>hDistinct (x.injective (effective_physical_offendpoint_injective g v hc h))
      have hR : edge (offEndpoint v.val (x j.castSucc).val.val)
          (offEndpoint v.val (x j.succ).val.val)∈g.toFinset := by
        by_cases hh : edge (offEndpoint v.val (x j.castSucc).val.val)
            (offEndpoint v.val (x j.succ).val.val)∈g.toFinset
        · exact hh
        · exact (y.property.2.2 ⟨j,hh⟩).elim
      unfold effectivePhysicalLink
      rw [ite_eq_left ⟨hOff,hR⟩]
      exact inv_ne_zero hD
    · intro i j hij hEnds hEdge
      exact y.property.2.1 ⟨i,j,hij,hEnds,hEdge⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Function.Embedding.ext (fun _=>rfl)
  right_inv y := Subtype.ext (Subtype.ext rfl)

theorem adjacent_open_physical_word_discard
    (g : Graph) (v : GraphVertex g) {D : ℝ} {L a c : ℕ}
    (hD : D≠0) (hc : ∀ e∈g.toFinset,e.1<e.2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (t s : ℝ) (P : AdjacentEndpointFunctions g v L a c→ℝ)
    (hP : ∀ x,0≤P x)
    (hCov : ∀ x,|adjacentOpenPathCovariance
      (effectiveLabelPathLifetimes x.val (fun e=>law e.val)
        (effectiveProxyFullRimLaw g v law)) t s|≤P x) :
    let F (x : AdjacentEndpointFunctions g v L a c) := adjacentOpenPathCovariance
      (effectiveLabelPathLifetimes x.val (fun e=>law e.val) (effectiveProxyFullRimLaw g v law)) t s
    |(∑ x : AdjacentAnchoredPhysicalWord g v D L a c,F (adjacentAnchoredPhysicalToEndpoint x)) -
      ∑ x,F x| ≤
        (∑ x,if ¬Function.Injective x.val then P x else 0) +
        (∑ x,if Function.Injective x.val ∧ adjacentEndpointProperChord x then P x else 0) := by
  classical
  intro F
  let I := AdjacentEndpointFunctions g v L a c
  let e := adjacentKeptEndpointEquiv (L:=L) (a:=a) (c:=c) g v hD hc
  have hEq :
      (∑ x : AdjacentAnchoredPhysicalWord g v D L a c,F (adjacentAnchoredPhysicalToEndpoint x)) =
        ∑ x : {x : I // adjacentEndpointKeep x},F x.val :=
    Equiv.sum_comp e (fun x=>F x.val)
  have hSplit := Fintype.sum_subtype_add_sum_subtype (fun x : I=>adjacentEndpointKeep x) F
  rw [hEq,←hSplit,show ∀ A B : ℝ,A-(A+B) = -B from fun _ _=>by ring,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let R (x : I) := if ¬Function.Injective x.val then P x else 0
  let C (x : I) := if Function.Injective x.val ∧ adjacentEndpointProperChord x then P x else 0
  have hR (x : I) : 0≤R x := by unfold R; split; exacts [hP x,le_rfl]
  have hC (x : I) : 0≤C x := by unfold C; split; exacts [hP x,le_rfl]
  have hBad (x : {x : I // ¬adjacentEndpointKeep x}) : |F x.val|≤R x.val+C x.val := by
    by_cases hI : Function.Injective x.val.val
    · by_cases hCh : adjacentEndpointProperChord x.val
      · unfold C
        rw [ite_eq_left ⟨hI,hCh⟩]
        exact (hCov x.val).trans (le_add_of_nonneg_left (hR x.val))
      · have hMiss : adjacentEndpointNoRim x.val := by
          by_cases hh : adjacentEndpointNoRim x.val
          · exact hh
          · exact (x.property ⟨hI,hCh,hh⟩).elim
        rcases hMiss with ⟨j,hj⟩
        have hz : F x.val=0 :=
          adjacent_open_physical_word_missing_covariance_zero g v law x.val.val t s j hj
        rw [hz,abs_zero]
        exact add_nonneg (hR _) (hC _)
    · unfold R
      rw [ite_eq_left hI]
      exact (hCov x.val).trans (le_add_of_nonneg_right (hC x.val))
  refine (Finset.sum_le_sum (fun x _=>hBad x)).trans ?_
  change (∑ x : {x : I // ¬adjacentEndpointKeep x},(R+C) x.val)≤_
  have hPay := Fintype.sum_subtype_add_sum_subtype (fun x : I=>adjacentEndpointKeep x) (R+C)
  rw [←Finset.sum_add_distrib]
  change _ ≤ ∑ x : I, (R+C) x
  rw [←hPay]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun x _=>add_nonneg (hR _) (hC _)))

#print axioms adjacent_open_physical_word_discard
end
end JSP960.TrueFourCycle
