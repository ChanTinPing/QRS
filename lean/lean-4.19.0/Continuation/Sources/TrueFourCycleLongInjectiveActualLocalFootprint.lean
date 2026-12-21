module

public import TrueFourCycleLongInjectiveArmFibre
public import TrueFourCycleIndependentOffShortActualRowOperands
public import TrueFourCycleIndependentOffShortPairFootprintGraft
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The clean arm publishes exactly its new labels, with its two
starting labels adjoined. Empty arms are deliberately included. -/
theorem longInjective_physical_arm_footprint (u x : ℕ) (as : List ℕ) (W : DegreeGateWord)
    (h : longInjectiveArmRead u x as W) :
    ({u,x}:Finset ℕ)∪offRawFaceVerts W=({u,x}:Finset ℕ)∪as.toFinset := by
  induction as generalizing x W with
  | nil =>
    have hW : W=[] := List.length_eq_zero_iff.mp
      (longInjective_arm_read_length u x [] W h)
    simp [hW,offRawFaceVerts]
  | cons y ys ih =>
    cases W with
    | nil => exact False.elim h
    | cons z W =>
      obtain ⟨t,e⟩ := z
      have hTail := ih y W h.2.2
      have hHead := h.1
      rw [offRawFaceVerts,hHead]
      ext v
      have H := congrArg (fun A : Finset ℕ => v∈A) hTail
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.toFinset_cons,
        eq_iff_iff] at *
      tauto

theorem longInjective_actual_local_footprint
    (u x y : ℕ) (as bs : List ℕ) (A B : DegreeGateWord)
    (e : Edge) (t : Offer) (he : e∈t.edges)
    (hu : u∈faceVerts t) (hx : x∈faceVerts t) (hy : y∈faceVerts t)
    (hA : longInjectiveArmRead u x as A) (hB : longInjectiveArmRead u y bs B) :
    offNativePairFootprint e ((t,edge u x)::A) ((t,edge u y)::B) =
      faceVerts t∪as.toFinset∪bs.toFinset := by
  have hE := face_edge_endpoints (mem_faceEdges.mpr he)
  have hLA := longInjective_physical_arm_footprint u x as A hA
  have hLB := longInjective_physical_arm_footprint u y bs B hB
  unfold offNativePairFootprint offRawFaceVerts
  ext z
  have H := congrArg (fun F : Finset ℕ=>z∈F) hLA
  have K := congrArg (fun F : Finset ℕ=>z∈F) hLB
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_iff_iff] at *
  by_cases ht : z∈faceVerts t
  · simp only [ht, true_or, or_true]
  have hPair : ¬(z=e.1 ∨ z=e.2) := by rintro (rfl|rfl); exacts [ht hE.1,ht hE.2]
  have hLeft : ¬(z=u ∨ z=x) := by rintro (rfl|rfl); exacts [ht hu,ht hx]
  have hRight : ¬(z=u ∨ z=y) := by rintro (rfl|rfl); exacts [ht hu,ht hy]
  simp only [hLeft,hRight,false_or] at H K
  simp only [hPair,ht,false_or,H,K]

theorem longInjective_actual_local_footprint_card
    (u x y : ℕ) (as bs : List ℕ) (A B : DegreeGateWord) (old : Finset ℕ)
    (e : Edge) (t : Offer) (he : e∈t.edges)
    (hu : u∈faceVerts t) (hx : x∈faceVerts t) (hy : y∈faceVerts t)
    (ht : faceVerts t⊆old) (hSafe : longInjectiveProtectedArms old as bs)
    (hA : longInjectiveArmRead u x as A) (hB : longInjectiveArmRead u y bs B) :
    (offNativePairFootprint e ((t,edge u x)::A) ((t,edge u y)::B)).card=
      3+as.length+bs.length := by
  rw [longInjective_actual_local_footprint u x y as bs A B e t he hu hx hy hA hB]
  have hLA : Disjoint (faceVerts t) as.toFinset := by
    refine Finset.disjoint_left.mpr fun z hz ha=>?_ 
    exact hSafe.2.2.1 z (List.mem_toFinset.mp ha) (ht hz)
  have hLB : Disjoint (faceVerts t∪as.toFinset) bs.toFinset := by
    refine Finset.disjoint_left.mpr fun z hz hb=>?_ 
    rcases Finset.mem_union.mp hz with h|h
    · exact hSafe.2.2.2.1 z (List.mem_toFinset.mp hb) (ht h)
    · exact List.disjoint_left.mp hSafe.2.2.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp hb)
  rw [Finset.card_union_of_disjoint hLB,Finset.card_union_of_disjoint hLA,
    faceVerts_card,List.toFinset_card_of_nodup hSafe.1,List.toFinset_card_of_nodup hSafe.2.1]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
