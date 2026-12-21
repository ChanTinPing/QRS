module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveBranchSum
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralSlotSimplify
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

/-- Preserve the whole-roster length bounds and pay the actual
open-cone/tetra remainder once, after taking the triangle inequality
over lengths. No cancellation inside a raw clock cell is used here. -/
theorem effective_proxy_mixed_slot_sum
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (S : Finset ℕ)
    {t s : ℝ} (_ht : t∈Set.Icc (0:ℝ) 1) (_hs : s∈Set.Icc (0:ℝ) 1)
    (_hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (_hS : S⊆range (2*nativeTerminalDepth n+1)) :
    let g := host (physicalCompleteGraph n) h
    let T := liveProposals (physicalCompleteOffers n) g
    let Ψ (q : CutFace T) i := ∑ j : Fin 2,∑ L∈S,effectiveProxyActualActiveBranch n q.val i j h L t s
    let C (q : CutFace T) i := ∑ L∈S,effectiveProxyActualNeutralBranch n q.val i h L s
    ∀ A B E F : ℝ,
    (∀ j : Fin 2,∀ L∈S,(∑ q : CutFace T,∑ i : Fin 3,
      |effectiveProxyActualActiveBranch n q.val i j h L t s|)≤A) →
    (∀ L∈S,(∑ q : CutFace T,∑ i : Fin 3,
      |effectiveProxyActualNeutralBranch n q.val i h L s|)≤B) →
    (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t s-Ψ q i|)≤E →
    (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h s-C q i|)≤F →
    ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t s|)≤2*(S.card:ℝ)*A+E) ∧
    ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h s|)≤(S.card:ℝ)*B+F) := by
  classical
  intro g T Ψ C A B E F hA hB hE hF
  have hAbs (X Y : CutFace T→Fin 3→ℝ) :
      (∑ q : CutFace T,∑ i : Fin 3,|X q i|)≤
        (∑ q : CutFace T,∑ i : Fin 3,|Y q i|)+(∑ q : CutFace T,∑ i : Fin 3,|X q i-Y q i|) := by
    simp only [←sum_add_distrib]
    refine sum_le_sum fun q _=>sum_le_sum fun i _=>?_
    have H := abs_add_le (Y q i) (X q i-Y q i)
    rwa [show Y q i+(X q i-Y q i)=X q i by ring] at H
  have hΨ : (∑ q : CutFace T,∑ i : Fin 3,|Ψ q i|)≤2*(S.card:ℝ)*A := by
    calc
      _ ≤ ∑ q : CutFace T,∑ i : Fin 3,∑ j : Fin 2,∑ L∈S,
          |effectiveProxyActualActiveBranch n q.val i j h L t s| := by
        refine sum_le_sum fun q _=>sum_le_sum fun i _=>?_
        unfold Ψ
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _=>abs_sum_le_sum_abs _ _)
      _ = ∑ j : Fin 2,∑ L∈S,∑ q : CutFace T,∑ i : Fin 3,
          |effectiveProxyActualActiveBranch n q.val i j h L t s| := by
        let W (q : CutFace T) (i : Fin 3) (j : Fin 2) (L : ℕ) :=
          |effectiveProxyActualActiveBranch n q.val i j h L t s|
        change (∑ q,∑ i,∑ j,∑ L∈S,W q i j L)=(∑ j,∑ L∈S,∑ q,∑ i,W q i j L)
        calc
          _ = ∑ q,∑ j,∑ i,∑ L∈S,W q i j L :=
            sum_congr rfl fun q _=>sum_comm
          _ = ∑ j,∑ q,∑ i,∑ L∈S,W q i j L := sum_comm
          _ = ∑ j,∑ q,∑ L∈S,∑ i,W q i j L :=
            sum_congr rfl fun j _=>sum_congr rfl fun q _=>sum_comm
          _ = _ := sum_congr rfl fun j _=>sum_comm
      _ ≤ ∑ _j : Fin 2,∑ _L∈S,A := sum_le_sum fun j _=>sum_le_sum fun L hL=>hA j L hL
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring
  have hC : (∑ q : CutFace T,∑ i : Fin 3,|C q i|)≤(S.card:ℝ)*B := by
    calc
      _ ≤ ∑ q : CutFace T,∑ i : Fin 3,∑ L∈S,
          |effectiveProxyActualNeutralBranch n q.val i h L s| :=
        sum_le_sum fun q _=>sum_le_sum fun i _=>abs_sum_le_sum_abs _ _
      _ = ∑ L∈S,∑ q : CutFace T,∑ i : Fin 3,
          |effectiveProxyActualNeutralBranch n q.val i h L s| := by
        let W (q : CutFace T) (i : Fin 3) (L : ℕ) :=
          |effectiveProxyActualNeutralBranch n q.val i h L s|
        change (∑ q,∑ i,∑ L∈S,W q i L)=(∑ L∈S,∑ q,∑ i,W q i L)
        calc
          _ = ∑ q,∑ L∈S,∑ i,W q i L := sum_congr rfl fun q _=>sum_comm
          _ = _ := sum_comm
      _ ≤ ∑ _L∈S,B := sum_le_sum fun L hL=>hB L hL
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
  exact ⟨(hAbs (fun q i=>rawProxyNativeΨ n q.val i h t s) Ψ).trans (add_le_add hΨ hE),(hAbs (fun q i=>rawProxyNativeC n q.val i h s) C).trans (add_le_add hC hF)⟩

#print axioms effective_proxy_mixed_slot_sum
end
end JSP960.TrueFourCycle
