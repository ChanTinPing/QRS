module

public import TrueFourCycleNativeTerminalCanonicalNoise
public import TrueFourCycleNativeTerminalGeometry
public import TrueFourCycleConditionalParts
public import TrueFourCycleRimRestoration
@[expose] public section

/-! Exact natural C4 conditional mean on the same accepted cutoff used
by the late-noise theorem. For each rim, disabling the internal types
keeps the same priority roster. The restoration difference is carried
separately from the signed external terms. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped BigOperators
noncomputable section

def nativeRimEdges {n : ℕ} (a b c d : Fin n) : Fin 4→Edge :=
  ![edge a.val b.val,edge b.val c.val,edge c.val d.val,edge d.val a.val]

def nativeRimInternal {n : ℕ} (a b c d : Fin n) (U : Offer) : Bool :=
  decide (faceVerts U⊆({a.val,b.val,c.val,d.val}:Finset ℕ))

def nativeRimOffGraph {n : ℕ} (T : Finset Offer) (g : Graph) (a b c d : Fin n)
    (r : SuffixRanks T g) : Graph :=
  (scan g ((rankList r).filter fun U => !nativeRimInternal a b c d U)).1

def nativeRimOffReadout {n : ℕ} (T : Finset Offer) (g : Graph) (a b c d : Fin n)
    (r : SuffixRanks T g) (j : Fin 4) : ℝ :=
  bit (decide (nativeRimEdges a b c d j∈nativeRimOffGraph T g a b c d r))

def nativeRimRestoreTerm {n : ℕ} (T : Finset Offer) (g : Graph) (p : ℝ) (a b c d : Fin n) : ℝ :=
  mean (suffixLaw T g) (fun r =>
    (∏ j, (terminalRimReadout T g (nativeRimEdges a b c d) r j-p))-
      (∏ j, (nativeRimOffReadout T g a b c d r j-p)))

def nativeRimIndependentOff {n : ℕ} (T : Finset Offer) (g : Graph) (p : ℝ) (a b c d : Fin n) : ℝ :=
  ∏ j,(suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g a b c d) j-p)

def nativeRimAdjacentOff {n : ℕ} (T : Finset Offer) (g : Graph) (p : ℝ) (a b c d : Fin n) : ℝ :=
  ∑ S∈adjacentRimPairs,
    suffixPartitionContribution (suffixLaw T g) (nativeRimOffReadout T g a b c d) p S

def nativeRimHigherOff {n : ℕ} (T : Finset Offer) (g : Graph) (p : ℝ) (a b c d : Fin n) : ℝ :=
  ∑ S∈higherOrOppositeRims,
    suffixPartitionContribution (suffixLaw T g) (nativeRimOffReadout T g a b c d) p S

theorem mean_subtraction {W : Type*} (Q : OutcomeLaw W) (a b : W→ℝ) :
    mean Q (fun w => a w-b w)=mean Q a-mean Q b := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem native_rim_internal_off_split {n : ℕ} (T : Finset Offer) (g : Graph) (p : ℝ) (a b c d : Fin n) :
    mean (suffixLaw T g) (fun r => ∏ j,(terminalRimReadout T g (nativeRimEdges a b c d) r j-p)) =
      nativeRimRestoreTerm T g p a b c d + nativeRimIndependentOff T g p a b c d +
        nativeRimAdjacentOff T g p a b c d+nativeRimHigherOff T g p a b c d := by
  unfold nativeRimRestoreTerm nativeRimIndependentOff nativeRimAdjacentOff nativeRimHigherOff
  rw [mean_subtraction]
  have h := exact_c4_conditional_adjacent_remainder (suffixLaw T g) (nativeRimOffReadout T g a b c d) p
  linarith only [h]

theorem native_c4_distinct_cycle_literal_rim (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ)
    (hG : Canonical g) (r : SuffixRanks T g) (a b c d : Fin n) (h : distinctCycle a b c d) :
    cycleWeight (centeredAdjacency (terminalEdgeMask (c4PhaseHost n (suffixTerminal T g r))) p) a b c d =
      ∏ j,(terminalRimReadout T g (nativeRimEdges a b c d) r j-p) := by
  let H := suffixTerminal T g r
  have hH : Canonical H := fun e he => hG e (mem_of_mem_scan _ _ he)
  change cycleWeight (centeredAdjacency (terminalEdgeMask (c4PhaseHost n H)) p) a b c d=_
  have hE (x y : Fin n) (hn : x≠y) :
      centeredAdjacency (terminalEdgeMask (c4PhaseHost n H)) p x y =
      bit (decide (edge x.val y.val∈H))-p := by
    rw [native_c4_mask_eq_sorted n H hH]
    unfold centeredAdjacency
    rw [ite_eq_right hn]
    rfl
  obtain ⟨hab,_,had,hbc,_,hcd⟩ := h
  unfold cycleWeight
  rw [hE a b hab,hE b c hbc,hE c d hcd,hE d a had.symm]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp only [terminalRimReadout,nativeRimEdges,Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one]
  change _ = (bit (decide (edge a.val b.val∈H))-p)*
    ((bit (decide (edge b.val c.val∈H))-p)*((bit (decide (edge c.val d.val∈H))-p)*
    (bit (decide (edge d.val a.val∈H))-p)))
  ring

theorem true_c4_mean_rim_restore_and_exterior (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ)
    (hG : Canonical g) :
    8*nativeTerminalC4Mean n T g p =
      cycleFold (nativeRimRestoreTerm (n:=n) T g p) +
      cycleFold (nativeRimIndependentOff (n:=n) T g p) +
      cycleFold (nativeRimAdjacentOff (n:=n) T g p) +
      cycleFold (nativeRimHigherOff (n:=n) T g p) := by
  have hMean : nativeTerminalC4Mean n T g p =
      mean (suffixLaw T g) (fun r => nativeTerminalC4Score n (suffixTerminal T g r) p) :=
    exact_suffix_c4_functional n T g p id
  rw [hMean]
  let V (r : SuffixRanks T g) (a b c d : Fin n) :=
    if distinctCycle a b c d then ∏ j,(terminalRimReadout T g (nativeRimEdges a b c d) r j-p) else 0
  have hR (r : SuffixRanks T g) :
      8*nativeTerminalC4Score n (suffixTerminal T g r) p=∑ a,∑ b,∑ c,∑ d,V r a b c d := by
    unfold nativeTerminalC4Score signedC4
    rw [show ∀ u : ℝ,(8:ℝ)*(u/8)=u by intro u; ring]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : distinctCycle a b c d
    · simp only [V,ite_eq_left h]
      exact native_c4_distinct_cycle_literal_rim n T g p hG r a b c d h
    · simp [V,h]
  unfold mean cycleFold
  simp only [Finset.mul_sum]
  simp_rw [show ∀ r, (8:ℝ)*((suffixLaw T g).weight r*nativeTerminalC4Score n (suffixTerminal T g r) p)=
    (suffixLaw T g).weight r*(8*nativeTerminalC4Score n (suffixTerminal T g r) p) by intros; ring,
    hR,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=(suffixLaw T g).outcomes)]
  have hS (a b c d : Fin n) :
      (∑ r∈(suffixLaw T g).outcomes,(suffixLaw T g).weight r*V r a b c d) =
        (if distinctCycle a b c d then
          nativeRimRestoreTerm T g p a b c d+nativeRimIndependentOff T g p a b c d+
            nativeRimAdjacentOff T g p a b c d+nativeRimHigherOff T g p a b c d else 0) := by
    by_cases h : distinctCycle a b c d
    · simp only [V,ite_eq_left h]
      exact native_rim_internal_off_split T g p a b c d
    · simp [V,h]
  simp only [hS]
  have hD (a b c d : Fin n) {x y z w : ℝ} :
      (if distinctCycle a b c d then x+y+z+w else 0)=
        (if distinctCycle a b c d then x else 0)+(if distinctCycle a b c d then y else 0)+
        (if distinctCycle a b c d then z else 0)+(if distinctCycle a b c d then w else 0) := by
    split <;> simp_all
  simp only [hD,Finset.sum_add_distrib]

end
end JSP960.TrueFourCycle

