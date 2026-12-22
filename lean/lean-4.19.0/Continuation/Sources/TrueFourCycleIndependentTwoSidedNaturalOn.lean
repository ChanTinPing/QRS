module

-- Unverified source: identify the actual ON independent sector before comparison.
public import TrueFourCycleIndependentTwoSidedEdgeMatrix
public import TrueFourCycleRawProxyTerminalRank
public import TrueFourCycleNaturalMeanDecomposition
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

def nativeIndependentOnMatrix (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (p : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  signedCenter (twoSidePhysicalMatrix n (rawProxyHost n h)
    (fun e=>nativeRawProxyFull n h e.val 1)) p

def nativeIndependentOnRimFromSuffix {n : ℕ} (T : Finset Offer) (g : Graph)
    (p : ℝ) (a b c d : Fin n) : ℝ :=
  ∏ j,(suffixMarginal (suffixLaw T g) (terminalRimReadout T g (nativeRimEdges a b c d)) j-p)

theorem native_independent_on_matrix_apply (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (p : ℝ) (u v : Fin n) (huv : u≠v) :
    nativeIndependentOnMatrix n h p u v =
      mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
        (fun w=>pind (edge u.val v.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w))-p := by
  let g := rawProxyHost n h
  let T := physicalCompleteOffers n
  let e := edge u.val v.val
  have hEdge : canonicalEdge u.val v.val=e := rfl
  unfold nativeIndependentOnMatrix signedCenter
  simp only [ite_eq_right huv,sub_zero]
  by_cases he : e∈g.toFinset
  · have hh : u≠v ∧ canonicalEdge u.val v.val∈g.toFinset := ⟨huv,by rw [hEdge]; exact he⟩
    unfold twoSidePhysicalMatrix
    rw [dite_eq_left hh]
    change nativeRawProxyFull n h (canonicalEdge u.val v.val) 1-p=_
    rw [hEdge,native_raw_proxy_full_at_one_is_conditional]
  · have hh : ¬(u≠v ∧ canonicalEdge u.val v.val∈g.toFinset) := fun hc=>he (hEdge ▸ hc.2)
    unfold twoSidePhysicalMatrix
    rw [dite_eq_right hh]
    have hNo (w : SuffixRanks T g) : e∉suffixTerminal T g w := by
      intro hv
      apply he
      apply List.mem_toFinset.mpr
      exact mem_of_mem_scan _ _ hv
    change 0-p=mean (suffixLaw T g) (fun w=>pind (e∈suffixTerminal T g w))-p
    simp [mean,pind,hNo]

theorem native_rim_on_bit_eq_pind {P : Prop} [Decidable P] :
    bit (decide P)=pind P := by by_cases h : P <;> simp [h,bit,pind]

theorem native_independent_on_cycle_literal (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (p : ℝ) (a b c d : Fin n) (hD : distinctCycle a b c d) :
    cycleWeight (nativeIndependentOnMatrix n h p) a b c d =
      nativeIndependentOnRimFromSuffix (physicalCompleteOffers n) (rawProxyHost n h) p a b c d := by
  obtain ⟨hab,_,had,hbc,_,hcd⟩ := hD
  unfold cycleWeight nativeIndependentOnRimFromSuffix
  rw [native_independent_on_matrix_apply n h p a b hab,native_independent_on_matrix_apply n h p b c hbc,
    native_independent_on_matrix_apply n h p c d hcd,native_independent_on_matrix_apply n h p d a had.symm]
  let T := physicalCompleteOffers n
  let g := rawProxyHost n h
  let rim := nativeRimEdges a b c d
  have hRim (j : Fin 4) :
      suffixMarginal (suffixLaw T g) (terminalRimReadout T g rim) j =
        mean (suffixLaw T g) (fun w => pind (rim j ∈ suffixTerminal T g w)) := by
    unfold suffixMarginal
    congr 1
    funext w
    exact native_rim_on_bit_eq_pind
  change _ = ∏ j, (suffixMarginal (suffixLaw T g) (terminalRimReadout T g rim) j - p)
  simp_rw [hRim]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp only [rim,nativeRimEdges,Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one]
  ring

theorem native_independent_on_matches_natural_cyclefold (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (p : ℝ) :
    8*signedC4 (nativeIndependentOnMatrix n h p) =
      cycleFold (nativeIndependentOnRimFromSuffix (n := n) (physicalCompleteOffers n) (rawProxyHost n h) p) := by
  unfold signedC4 cycleFold
  rw [show ∀ x : ℝ,8*(x/8)=x by intro x; ring]
  refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>
    Finset.sum_congr rfl (fun c _=>Finset.sum_congr rfl (fun d _=>?_))))
  by_cases hD : distinctCycle a b c d
  · simpa only [ite_eq_left hD] using native_independent_on_cycle_literal n h p a b c d hD
  · simp only [ite_eq_right hD]

#print axioms native_independent_on_matches_natural_cyclefold
end
end JSP960.TrueFourCycle
