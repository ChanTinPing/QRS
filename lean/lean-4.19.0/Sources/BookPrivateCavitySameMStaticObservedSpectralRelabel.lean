module


public import BookPrivateCavitySameMStaticObservedActualRankCarrier
public import CriticalQueryTrueResidualForestSpectralDeletion
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.CriticalQuery.FixedSample JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.HistoryExpectation
open scoped BigOperators

variable {U W : Type*} [Fintype U] [Fintype W]

theorem forestMeanDegree_relabel_univ (e : U≃W) (G : SimpleGraph U) (H : SimpleGraph W)
    (h : ∀ x y,G.Adj x y ↔ H.Adj (e x) (e y)) :
    forestActualMeanDegree Finset.univ G=forestActualMeanDegree Finset.univ H := by
  classical
  have he : ∀ x y,forestAdjMatrix G x y=forestAdjMatrix H (e x) (e y) := by
    intro x y
    by_cases hxy : G.Adj x y
    · simp only [forestAdjMatrix,ite_eq_left hxy,ite_eq_left ((h x y).mp hxy)]
    · simp only [forestAdjMatrix,ite_eq_right hxy,ite_eq_right (fun hy=>hxy ((h x y).mpr hy))]
  unfold forestActualMeanDegree forestUniformMean forestHostDegree
  simp only [Finset.card_univ,he]
  have eqC := Fintype.card_congr e
  rw [eqC]
  congr 1
  have hd (x : U) : (∑ y,forestAdjMatrix H (e x) (e y))=∑ y,forestAdjMatrix H (e x) y :=
    e.sum_comp (fun y=>forestAdjMatrix H (e x) y)
  simp_rw [hd]
  exact e.sum_comp (fun x=>∑ y,forestAdjMatrix H x y)

theorem forestSpectral_relabel_univ_one_side (e : U≃W) (G : SimpleGraph U) (H : SimpleGraph W)
      (h : ∀ x y,G.Adj x y ↔ H.Adj (e x) (e y))
      (B : ℝ) (hH : forestSpectralOpOK Finset.univ H B) : forestSpectralOpOK Finset.univ G B := by
  intro f
  let g : W→ℝ := fun y=>f (e.symm y)
  let α := forestActualMeanDegree Finset.univ H/(Fintype.card W:ℝ)
  have hMean := forestMeanDegree_relabel_univ e G H h
  have hcard := Fintype.card_congr e
  have hAdj : ∀ x y,forestAdjMatrix G x y=forestAdjMatrix H (e x) (e y) := by
    intro x y
    by_cases hxy : G.Adj x y
    · simp only [forestAdjMatrix,ite_eq_left hxy,ite_eq_left ((h x y).mp hxy)]
    · simp only [forestAdjMatrix,ite_eq_right hxy,ite_eq_right (fun hy=>hxy ((h x y).mpr hy))]
  have hKer (x : U) : forestKernelApply Finset.univ
        (fun x y=>forestAdjMatrix G x y-forestActualMeanDegree Finset.univ G/((Finset.univ : Finset U).card:ℝ)) f x =
      forestKernelApply Finset.univ (fun x y=>forestAdjMatrix H x y-α) g (e x) := by
    unfold forestKernelApply
    simp only [Finset.card_univ,hcard,hMean,hAdj]
    have h' := e.sum_comp (fun y=>(forestAdjMatrix H (e x) y-α)*g y)
    simpa only [g,Equiv.symm_apply_apply] using h'
  unfold forestSq
  simp_rw [hKer]
  rw [e.sum_comp (fun x=>(forestKernelApply Finset.univ (fun x y=>forestAdjMatrix H x y-α) g x)^2)]
  have hf : (∑ x,(f x)^2)=∑ y,(g y)^2 := by
    simpa only [g] using (e.symm.sum_comp (fun x=>(f x)^2)).symm
  rw [hf]
  exact hH g

theorem forestSpectral_relabel_univ (e : U≃W) (G : SimpleGraph U) (H : SimpleGraph W)
    (h : ∀ x y,G.Adj x y ↔ H.Adj (e x) (e y)) (B : ℝ) :
    forestSpectralOpOK Finset.univ G B ↔ forestSpectralOpOK Finset.univ H B := by
  refine ⟨?_, forestSpectral_relabel_univ_one_side e G H h B⟩
  intro hG
  apply forestSpectral_relabel_univ_one_side e.symm H G ?_ B hG
  intro x y
  simpa only [Equiv.apply_symm_apply] using (h (e.symm x) (e.symm y)).symm

theorem physicalStaticRankCarrier_spectral_relabel
    (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) (Bsq : ℝ) :
    let N := Fintype.card V+2
    let G := physicalStaticRankCarrier V r
    forestSpectralOpOK Finset.univ (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1) Bsq ↔
      forestSpectralOpOK Finset.univ (removalSimpleGraph N
        (actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r)) Bsq := by
  classical
  let N := Fintype.card V+2
  let G := physicalStaticRankCarrier V r
  let A := actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r
  let e := staticCarrierRelabel V
  apply forestSpectral_relabel_univ e _ _ _ Bsq
  intro u v
  change G.1 u v=true ↔ e u≠e v ∧ canonicalEdge (e u).val (e v).val∈A
  constructor
  · intro h
    have huv : u≠v := by
      intro hh
      subst v
      rw [G.2.2.1] at h
      cases h
    exact ⟨fun hh=>huv (e.injective hh),of_decide_eq_true h⟩
  · rintro ⟨_,h⟩
    exact decide_eq_true h

theorem actualPhysicalStaticMass_spectral_eq_uniform
    (V : Type*) [Fintype V] [DecidableEq V] (Bsq : ℝ) :
    let N := Fintype.card V+2
    weightedTest (actualPhysicalStaticMass V) (actualStaticSpectralBad Bsq)=
    greedyMean (physicalCompleteOffers N) (removalSpectralFailReward N Bsq)
      (N.choose 2) (physicalCompleteGraph N) := by
  classical
  let N := Fintype.card V+2
  let T := physicalCompleteOffers N
  let g := physicalCompleteGraph N
  have hLen : g.length ≤ N.choose 2 := by
    change (physicalCompleteEdges N).toList.length≤N.choose 2
    rw [Finset.length_toList,physicalCompleteEdges_card]
  let p (G : Graph) : Bool := decide (¬forestSpectralOpOK Finset.univ (removalSimpleGraph N G) Bsq)
  have h := actual_rank_terminal_query_eq_uniform_deletion T g (completeInitial_nodup N) p (N.choose 2) hLen
  change weightedTest (actualPhysicalStaticMass V) (actualStaticSpectralBad Bsq)=greedyMean T
    (fun G=>bit (p G)) (N.choose 2) g
  rw [←h]
  unfold actualPhysicalStaticMass actualStaticRankPush
  rw [weightedTest_pushforward_finite,prob_eq_fullWeight]
  unfold weightedTest
  apply Finset.sum_congr rfl
  intro r _
  have he : actualStaticSpectralBad Bsq (physicalStaticRankCarrier V r)=p (actualRankTerminal T g r) := by
    simp only [actualStaticSpectralBad,p,decide_eq_decide,not_congr (physicalStaticRankCarrier_spectral_relabel V r Bsq)]
    rfl
  dsimp only
  simp only [he]
  cases p (actualRankTerminal T g r) <;> simp [bit,T,N]

end JSP960.BookPrivateCavity.SameM
