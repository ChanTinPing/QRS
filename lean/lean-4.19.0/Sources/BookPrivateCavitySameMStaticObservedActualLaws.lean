module


public import BookPrivateCavitySameMStaticObservedActualRankCarrier
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly Filter
open scoped BigOperators Topology
variable (V : Type*) [Fintype V] [DecidableEq V]

noncomputable def actualPhysicalStaticLaw : OutcomeLaw (StaticParityGraphType V ((Fintype.card V+1)%2)) := by
  classical
  exact ⟨Finset.univ,actualPhysicalStaticMass V,(fun G _=>actualPhysicalStaticMass_nonneg V G),
    actualPhysicalStaticMass_total V⟩

noncomputable def actualSameMCandidateLaw : OutcomeLaw (StaticParityGraphType V ((Fintype.card V+1)%2)) := by
  classical
  refine ⟨Finset.univ,(fun G=>uniformMatchingSection staticGraphEdgeCount
    (actualPhysicalStaticMass V) (staticGraphEdgeCount G)),(fun G _=>uniformMatchingSection_nonneg staticGraphEdgeCount
    (actualPhysicalStaticMass V) (actualPhysicalStaticMass_nonneg V) _),?_⟩
  rw [uniformMatchingSection_total]
  exact actualPhysicalStaticMass_total V

theorem actualPhysicalStaticLaw_fullWeight
    (G : StaticParityGraphType V ((Fintype.card V+1)%2)) :
    letI : DecidableEq (StaticParityGraphType V ((Fintype.card V+1)%2)) := Classical.decEq _
    fullWeight (actualPhysicalStaticLaw V) G=actualPhysicalStaticMass V G := by
  classical
  simp [fullWeight,actualPhysicalStaticLaw]

theorem actualSameMCandidateLaw_fullWeight
    (G : StaticParityGraphType V ((Fintype.card V+1)%2)) :
    letI : DecidableEq (StaticParityGraphType V ((Fintype.card V+1)%2)) := Classical.decEq _
    fullWeight (actualSameMCandidateLaw V) G=
      uniformMatchingSection staticGraphEdgeCount (actualPhysicalStaticMass V) (staticGraphEdgeCount G) := by
  classical
  simp [fullWeight,actualSameMCandidateLaw]

theorem actualPhysicalStaticLaw_prob (p : StaticParityGraphType V ((Fintype.card V+1)%2)→Bool) :
    prob (actualPhysicalStaticLaw V) p=weightedTest (actualPhysicalStaticMass V) p := by
  classical
  unfold prob weightedTest
  change (∑ G,actualPhysicalStaticMass V G*bit (p G))=_
  apply Finset.sum_congr rfl
  intro G _
  cases h : p G <;> simp [h,bit]

theorem actualPhysicalStaticLaw_overlap (p : StaticParityGraphType V ((Fintype.card V+1)%2)→Bool) :
    letI : DecidableEq (StaticParityGraphType V ((Fintype.card V+1)%2)) := Classical.decEq _
    overlapProb (actualPhysicalStaticLaw V) (actualSameMCandidateLaw V) p=
      weightedTest (staticCommonMass (actualPhysicalStaticMass V)) p := by
  classical
  unfold overlapProb weightedTest
  apply Finset.sum_congr rfl
  intro G _
  rw [actualPhysicalStaticLaw_fullWeight,actualSameMCandidateLaw_fullWeight]
  cases h : p G <;> simp [h,bit,staticCommonMass]

theorem actualSameMCandidateLaw_matched_mass (m : Fin (Fintype.card (Sym2 (V⊕Bool))+1)) :
    prob (actualSameMCandidateLaw V) (fun G=>decide (staticGraphEdgeCount G=m))=
      prob (actualPhysicalStaticLaw V) (fun G=>decide (staticGraphEdgeCount G=m)) := by
  classical
  rw [actualPhysicalStaticLaw_prob]
  unfold prob
  change (∑ G,uniformMatchingSection staticGraphEdgeCount (actualPhysicalStaticMass V) (staticGraphEdgeCount G)*bit
    (decide (staticGraphEdgeCount G=m)))=_
  simp only [weightedTest,bit,decide_eq_true_eq,mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter,←Finset.sum_filter]
  exact uniformMatchingSection_section_mass staticGraphEdgeCount (actualPhysicalStaticMass V) m

end JSP960.BookPrivateCavity.SameM

