module

public import TerminalDegreeLateEnergyThinSameMOne
public import TrueFourCycleNativeTerminalRankTransfer
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.GlobalRankLaw
open scoped BigOperators Topology Classical
noncomputable section
variable {V Z : Type*} [Fintype V] [Fintype Z] [DecidableEq V] [DecidableEq Z]

omit [DecidableEq V] [DecidableEq Z] in
theorem relabel_observedDensity (e : V≃Z) (A : Z→Z→Bool) :
    observedDensity (fun u v=>A (e u) (e v))=observedDensity A := by
  classical
  unfold observedDensity observedDegree
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun x=>Fintype.sum_equiv e _ _ fun _=>rfl

theorem relabel_signedC4 (e : V≃Z) (B : Z→Z→ℝ) :
    signedC4 (fun u v=>B (e u) (e v))=signedC4 B := by
  classical
  unfold signedC4
  congr 1
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.sum_equiv e
  intro b
  apply Fintype.sum_equiv e
  intro c
  apply Fintype.sum_equiv e
  intro d
  have hD : distinctCycle a b c d ↔ distinctCycle (e a) (e b) (e c) (e d) := by
    simp [distinctCycle]
  simp only [hD,cycleWeight]

theorem relabel_physicalCenteredC4Ratio (e : V≃Z) (A : Z→Z→Bool) :
    physicalCenteredC4Ratio (fun u v=>A (e u) (e v))=physicalCenteredC4Ratio A := by
  classical
  unfold physicalCenteredC4Ratio centeredC4Capacity
  rw [relabel_observedDensity e A,Fintype.card_congr e]
  congr 1
  have h : centeredAdjacency (fun u v=>A (e u) (e v)) (observedDensity A)=
      fun u v=>centeredAdjacency A (observedDensity A) (e u) (e v) := by
    funext u v
    simp [centeredAdjacency]
  rw [h,relabel_signedC4]

def nativeTerminalEmpiricalC4Ratio (n : ℕ) (g : Graph) : ℝ :=
  let A := terminalEdgeMask (c4PhaseHost n g)
  nativeTerminalC4Score n g (observedDensity A)/centeredC4Capacity A

theorem physical_rank_carrier_C4_ratio (W : Type*) [Fintype W] [DecidableEq W]
    (r : ActualRank (physicalCompleteOffers (Fintype.card W+2))) :
    let n := Fintype.card W+2
    physicalCenteredC4Ratio (physicalStaticRankCarrier W r).1=
      nativeTerminalEmpiricalC4Ratio n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) := by
  classical
  intro n
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  let e := staticCarrierRelabel W
  let A := terminalEdgeMask (c4PhaseHost n g)
  have hCanon (k : Edge) (hk : k∈g) : k.1<k.2 := (physicalRankTerminal_labels n r hk).1
  have hAdj (u v : Fin n) : A u v=decide (edge u.val v.val∈g) := by
    unfold A terminalEdgeMask c4PhaseHost
    rw [Bool.decide_congr (Finset.mem_filter)]
    have h := show (c4PhaseSite n g (Sym2.mk u v)=true) ↔ edge u.val v.val∈g from by
      simp only [c4PhaseSite,Sym2.lift_mk]
      refine (Iff.of_eq (@decide_eq_true_eq (adjacent g u.val v.val) _)).trans ?_
      unfold adjacent
      rcases le_total u.val v.val with h|h
      · rw [show edge u.val v.val=(u.val,v.val) by change (min _ _,max _ _)=_; rw [min_eq_left h,max_eq_right h]]
        refine ⟨fun hh => hh.elim id ?_, Or.inl⟩
        intro hh
        have H := hCanon _ hh
        dsimp at H
        omega
      · rw [show edge u.val v.val=(v.val,u.val) by change (min _ _,max _ _)=_; rw [min_eq_right h,max_eq_left h]]
        refine ⟨fun hh => hh.elim ?_ id, Or.inr⟩
        intro hh
        have H := hCanon _ hh
        dsimp at H
        omega
    have hMem : Sym2.mk u v ∈ @Finset.univ _ (c4Sym2Fintype n) := @Finset.mem_univ _ (c4Sym2Fintype n) _
    exact Bool.decide_congr ((and_iff_right hMem).trans h)
  have hGraph : (physicalStaticRankCarrier W r).1=(fun u v=>A (e u) (e v)) := by
    funext u v
    change decide (edge (e u).val (e v).val∈g)=A (e u) (e v)
    exact (hAdj (e u) (e v)).symm
  rw [hGraph,relabel_physicalCenteredC4Ratio e A]
  rfl

def nativeRankC4Window (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : Bool :=
  decide (|nativeTerminalEmpiricalC4Ratio n
      (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)-8/3|<1/4)

theorem physical_rank_C4_window (W : Type*) [Fintype W] [DecidableEq W] :
    let n := Fintype.card W+2
    weightedTest (actualPhysicalStaticMass W)
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4)) =
    prob (t4RankN n) (nativeRankC4Window n) := by
  classical
  intro n
  unfold actualPhysicalStaticMass actualStaticRankPush
  rw [weightedTest_pushforward_finite,t4_weightedTest_fullWeight]
  apply congrArg (prob (t4RankN n))
  funext r
  unfold SameM.within nativeRankC4Window
  dsimp only
  exact Bool.decide_congr (by rw [physical_rank_carrier_C4_ratio])

theorem actual_static_sameM_TV_one_of_native_rank_C4
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hC4 : Tendsto (fun n=>prob (t4RankN n) (nativeRankC4Window n)) atTop (𝓝 1)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  apply actual_static_sameM_TV_one_of_true_C4 hInf
  have hn := (tendsto_add_atTop_nat 2).comp hInf
  exact (hC4.comp hn).congr (fun i=>(physical_rank_C4_window (W i)).symm)

#print axioms actual_static_sameM_TV_one_of_native_rank_C4
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
