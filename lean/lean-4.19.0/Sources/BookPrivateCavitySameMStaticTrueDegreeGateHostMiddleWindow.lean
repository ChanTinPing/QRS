module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMiddleCurvature
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGatePhysicalMarkedMiddle (N d q J : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  ((physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)).biUnion fun e =>
    (liveProposals (physicalCompleteOffers N) G).biUnion (degreeGatePhysicalMiddleMarkObjects N d q J G e)

def degreeGateMiddleSector (N d q m k l : ℕ) (G : Graph) :=
  if q+(k+l)+1≤d ∧ q+(m-l)+1≤d then degreeGateNativeMarkedSector N d (k+l) (m-l) k G else ∅

def degreeGatePhysicalNativeMiddle (N d q J : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  ((range (2*d+1)).filter fun m=>J<m).biUnion fun m => (range (m+1)).biUnion fun k =>
    (range (m-k+1)).biUnion fun l=>degreeGateMiddleSector N d q m k l G

theorem degree_gate_middle_object_keys (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (z : DegreeGateHostMarkedObject) (h : z∈degreeGatePhysicalMiddleMarkObjects N d q J G e t) :
    z.1=e ∧ z.2.2=t := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp h).1)
  exact ⟨rfl,rfl⟩

theorem degree_gate_sum_physical_mark_middle (N d q J : ℕ) (G : Graph)
    (F : DegreeGateHostMarkedObject→ℝ) :
    ∑ z∈degreeGatePhysicalMarkedMiddle N d q J G,F z =
    ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
    ∑ t∈liveProposals (physicalCompleteOffers N) G,
    ∑ z∈degreeGatePhysicalMiddleMarkObjects N d q J G e t,F z := by
  unfold degreeGatePhysicalMarkedMiddle
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro e _
    apply sum_biUnion
    intro a _ b _ hNe
    apply Finset.disjoint_left.mpr
    intro z ha hb
    exact hNe ((degree_gate_middle_object_keys N d q J G e a z ha).2.symm.trans
      (degree_gate_middle_object_keys N d q J G e b z hb).2)
  · intro e _ f _ hNe
    apply Finset.disjoint_left.mpr
    intro z he hf
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hf
    exact hNe ((degree_gate_middle_object_keys N d q J G e a z ha).1.symm.trans
      (degree_gate_middle_object_keys N d q J G f b z hb).1)

theorem degree_gate_physical_mark_middle_subset (N d q J : ℕ) (G : Graph) :
    degreeGatePhysicalMarkedMiddle N d q J G ⊆ degreeGatePhysicalNativeMiddle N d q J G := by
  intro z hz
  obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
  obtain ⟨t,_,hz⟩ := mem_biUnion.mp hz
  obtain ⟨m,hm,k,hk,l,hl,hL,hR,hz⟩ := degree_gate_middle_mark_object_sector N d q J G e t he z hz
  refine mem_biUnion.mpr ⟨m,hm,mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨l,hl,?_⟩⟩⟩
  simpa [degreeGateMiddleSector,hL,hR] using hz

def degreeGatePhysicalMiddleCurvAbs (N d q J : ℕ) (G : Graph) (s a : ℝ) : ℝ :=
  ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
  ∑ t∈liveProposals (physicalCompleteOffers N) G,
    |degreeGateNativeCurvMiddle N d q J G e t s a|

theorem degree_gate_physical_middle_curv_window (N d q J : ℕ) (G : Graph) (s a : ℝ) :
    degreeGatePhysicalMiddleCurvAbs N d q J G s a ≤ 2*degreeGateNativeLongMiddleAbs N d q J G s a := by
  let F := fun z=>|degreeGateNativeMarkedCoefficient N d G s a z|
  have hAbs : degreeGatePhysicalMiddleCurvAbs N d q J G s a ≤
      2*∑ z∈degreeGatePhysicalMarkedMiddle N d q J G,F z := by
    rw [degree_gate_sum_physical_mark_middle]
    simp only [mul_sum]
    unfold degreeGatePhysicalMiddleCurvAbs
    apply sum_le_sum
    intro e _
    apply sum_le_sum
    intro t _
    unfold degreeGateNativeCurvMiddle
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (show 0≤(2:ℝ) by norm_num)
  refine hAbs.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (degree_gate_physical_mark_middle_subset N d q J G)
    (fun x _ _=>abs_nonneg _)).trans ?_
  unfold degreeGatePhysicalNativeMiddle degreeGateNativeLongMiddleAbs
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro m _
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro k _
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro l _
  unfold degreeGateMiddleSector degreeGateNativeSectorAbs
  split_ifs <;> simp only [sum_empty,le_refl,F]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
