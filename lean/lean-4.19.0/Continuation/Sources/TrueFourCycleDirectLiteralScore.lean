module

public import TrueFourCycleDirectRawRimEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly Filter
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology Classical
noncomputable section

def nativeDirectLiteralRimOn (n : ℕ) (v : DirectFourLabels n)
    (j : Fin 4) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := host (physicalCompleteGraph n) h
  rawResourceMarginal (suffixCatalog (physicalCompleteOffers n) g).toFinset
    g (labelledOrdinaryRimEdge v.val j) 1

def nativeDirectLiteralRimOff (n : ℕ) (v : DirectFourLabels n)
    (j : Fin 4) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := host (physicalCompleteGraph n) h
  rawResourceMarginal (nativeDirectOffRoster n (directNamedRoots v) h).toFinset
    g (labelledOrdinaryRimEdge v.val j) 1

/-- Literal product of four actual survival marginals, each
centered at the supplied common realized density. The label order and
any vertex multiplicity are the exact ones of the ordinary-rim sum. -/
def nativeDirectLiteralProductDebt (n : ℕ) (p : ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ v : DirectFourLabels n,
    |(∏ j,(nativeDirectLiteralRimOn n v j h-p))-
     (∏ j,(nativeDirectLiteralRimOff n v j h-p))|

/-- Genuine exact S finite-sum wrapper. We can use pointwise in p
domination, keeping the evaluated p actual rather than moving it
inside the annealed suffix marginal. -/
theorem native_direct_literal_expected_cells (n : ℕ)
    (D : PrefixTrace (lowerCommonSteps n)→ℝ)
    (C : DirectFourLabels n→Finset Edge→PrefixTrace (lowerCommonSteps n)→ℝ)
    (B : ℝ) (hB : 0≤B)
    (hC : ∀ v S h,0≤C v S h)
    (hDom : ∀ h,traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      D h ≤ ∑ v : DirectFourLabels n,
        C v (within (directNamedRoots v) (host (physicalCompleteGraph n) h).toFinset) h)
    (hPay : ∀ v S,S∈directStaticSeedCells v →
      let G := physicalCompleteGraph n
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) G
      (∑ h∈Q.outcomes,Q.weight h*
        (if traceGood (nativeC4Strong n) 0 G h ∧
          within (directNamedRoots v) (host G h).toFinset=S then C v S h else 0))≤B) :
    let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
    (∑ h∈Q.outcomes,Q.weight h*
      (if traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h then D h else 0))≤
      64*(n:ℝ)^4*B := by
  classical
  intro Q
  let good : PrefixTrace (lowerCommonSteps n) → Prop := traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n)
  let score (v : DirectFourLabels n) (S : Finset Edge) (h : PrefixTrace (lowerCommonSteps n)) :=
    if within (directNamedRoots v) (host (physicalCompleteGraph n) h).toFinset=S then C v S h else 0
  have hDom' (h : PrefixTrace (lowerCommonSteps n)) (hg : good h) :
      D h ≤ ∑ v : DirectFourLabels n,∑ S∈directStaticSeedCells v,score v S h := by
    have hBound := hDom h hg
    refine hBound.trans ?_
    apply Finset.sum_le_sum
    intro v _
    have hSeed : within (directNamedRoots v) (host (physicalCompleteGraph n) h).toFinset
        ∈directStaticSeedCells v := by
      apply direct_literal_seed_mem
      intro e he
      have hStart := host_subset (physicalCompleteGraph n) h _ (List.mem_toFinset.mp he)
      exact ((completeInitial_mem n _ _).mp hStart).1
    have h₁ := Finset.single_le_sum (s:=directStaticSeedCells v)
      (a:=within (directNamedRoots v) (host (physicalCompleteGraph n) h).toFinset)
      (f:=fun S=>score v S h) (by intro S _; dsimp only [score]; split; exact hC _ _ _; exact le_rfl) hSeed
    simpa [score] using h₁
  calc
    _ ≤ ∑ h∈Q.outcomes,Q.weight h*
        (if good h then ∑ v : DirectFourLabels n,∑ S∈directStaticSeedCells v,score v S h else 0) := by
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
      by_cases he : good h
      · simpa [he,good] using hDom' h he
      · simp [he,good]
    _ = ∑ v : DirectFourLabels n,∑ S∈directStaticSeedCells v,
        ∑ h∈Q.outcomes,Q.weight h*(if good h then score v S h else 0) := by
      have h₁ h : (if good h then ∑ v : DirectFourLabels n,
          ∑ S∈directStaticSeedCells v,score v S h else 0) =
          ∑ v : DirectFourLabels n,∑ S∈directStaticSeedCells v,
          (if good h then score v S h else 0) := by
        by_cases he : good h <;> simp [he]
      simp only [h₁,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
    _ ≤ ∑ v : DirectFourLabels n,∑ _S∈directStaticSeedCells v,B := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro S hS
      have hp := hPay v S hS
      refine le_trans ?_ hp
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro h _
      change Q.weight h*(if good h then score v S h else 0)=_
      by_cases hg : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h <;>
        simp [score,good,hg,Q]
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,direct_static_cells_card,Finset.card_univ,Nat.cast_ofNat]
      have hK : (Fintype.card (DirectFourLabels n):ℝ)≤(n:ℝ)^4 := by exact_mod_cast direct_four_labels_card_le n
      nlinarith [mul_le_mul_of_nonneg_right hK (show 0≤64*B by positivity)]

end
end JSP960.TrueFourCycle
