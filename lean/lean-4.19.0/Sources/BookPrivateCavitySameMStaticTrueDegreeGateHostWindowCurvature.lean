module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostShortRootBound
public import BookPrivateCavitySameMStaticTrueDegreeGateHostAbsWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGatePhysicalMarkedWindow (N d J : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  ((physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)).biUnion fun e =>
    (liveProposals (physicalCompleteOffers N) G).biUnion (degreeGatePhysicalShortMarkObjects N d J G e)

def degreeGatePhysicalNativeWindow (N d J : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  (range (J+1)).biUnion fun m => (range (m+1)).biUnion fun k =>
    (range (m-k+1)).biUnion fun l=>degreeGateNativeMarkedSector N d (k+l) (m-l) k G

theorem degree_gate_mark_object_keys (N d J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (z : DegreeGateHostMarkedObject) (h : z∈degreeGatePhysicalShortMarkObjects N d J G e t) :
    z.1=e ∧ z.2.2=t := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp h).1)
  exact ⟨rfl,rfl⟩

theorem degree_gate_sum_physical_mark_window (N d J : ℕ) (G : Graph)
    (F : DegreeGateHostMarkedObject→ℝ) :
    ∑ z∈degreeGatePhysicalMarkedWindow N d J G,F z =
    ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
    ∑ t∈liveProposals (physicalCompleteOffers N) G,
    ∑ z∈degreeGatePhysicalShortMarkObjects N d J G e t,F z := by
  unfold degreeGatePhysicalMarkedWindow
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro e _
    apply sum_biUnion
    intro a _ b _ hNe
    apply Finset.disjoint_left.mpr
    intro z ha hb
    exact hNe ((degree_gate_mark_object_keys N d J G e a z ha).2.symm.trans
      (degree_gate_mark_object_keys N d J G e b z hb).2)
  · intro e _ f _ hNe
    apply Finset.disjoint_left.mpr
    intro z he hf
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hf
    exact hNe ((degree_gate_mark_object_keys N d J G e a z ha).1.symm.trans
      (degree_gate_mark_object_keys N d J G f b z hb).1)

theorem degree_gate_physical_mark_window_subset (N d J : ℕ) (G : Graph) :
    degreeGatePhysicalMarkedWindow N d J G ⊆ degreeGatePhysicalNativeWindow N d J G := by
  intro z hz
  obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
  obtain ⟨t,_,hz⟩ := mem_biUnion.mp hz
  obtain ⟨m,hm,k,hk,l,hl,hz⟩ := degree_gate_short_mark_object_member_sector N d J G e t he z hz
  exact mem_biUnion.mpr ⟨m,hm,mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨l,hl,hz⟩⟩⟩

theorem degree_gate_sum_biUnion_bound {ι α : Type*} (A : Finset ι) (S : ι→Finset α)
    (f : α→ℝ) (hf : ∀ x,0≤f x) :
    ∑ x∈A.biUnion S,f x ≤ ∑ j∈A,∑ x∈S j,f x := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.biUnion_insert,sum_insert ha]
    have h := Finset.sum_union_inter (s₁:=S a) (s₂:=A.biUnion S) (f:=f)
    have h₀ : 0≤∑ x∈S a∩A.biUnion S,f x := sum_nonneg (fun x _=>hf x)
    linarith

def degreeGatePhysicalShortCurvAbs (N d J : ℕ) (G : Graph) (s a : ℝ) : ℝ :=
  ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
  ∑ t∈liveProposals (physicalCompleteOffers N) G,
    |degreeGateNativeCurvShort N d J G e t s a|

theorem degree_gate_physical_short_curv_window (N d J : ℕ) (G : Graph) (s a : ℝ) :
    degreeGatePhysicalShortCurvAbs N d J G s a ≤ 2*degreeGateNativeWindowAbs N d J G s a := by
  let F := fun z=>|degreeGateNativeMarkedCoefficient N d G s a z|
  have hAbs : degreeGatePhysicalShortCurvAbs N d J G s a ≤
      2*∑ z∈degreeGatePhysicalMarkedWindow N d J G,F z := by
    rw [degree_gate_sum_physical_mark_window]
    simp only [mul_sum]
    unfold degreeGatePhysicalShortCurvAbs
    apply sum_le_sum
    intro e _
    apply sum_le_sum
    intro t _
    unfold degreeGateNativeCurvShort
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (show 0≤(2:ℝ) by norm_num)
  refine hAbs.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (degree_gate_physical_mark_window_subset N d J G)
    (fun x _ _=>abs_nonneg _)).trans ?_
  unfold degreeGatePhysicalNativeWindow degreeGateNativeWindowAbs
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro m _
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro k _
  exact degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
