module

public import BookPrivateCavitySameMStaticTrueDegreeGateRankTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_set_eligible (g : Graph) (t : Offer) :
    t.edges.toFinset⊆g.toFinset ↔ Eligible g t := by
  rw [eligible_iff_edges]
  simp only [Finset.subset_iff,List.mem_toFinset]

theorem degree_gate_set_remove (g : Graph) (hg : g.Nodup) (t : Offer) :
    (removeOffer g t).toFinset=g.toFinset\t.edges.toFinset := by
  rw [←degree_gate_filter_singleton g hg t]
  ext e
  classical
  simp [degreeGateFiltered,Finset.mem_sdiff,List.mem_filter]

theorem degree_gate_set_scan_correct (mask : Offer→Bool) (A : List Offer) (g : Graph) (hg : g.Nodup) :
    degreeGateSetScan mask A g.toFinset=(scan g (A.filter mask)).1.toFinset := by
  induction A generalizing g with
  | nil => rfl
  | cons t A ih =>
    cases hM : mask t
    · have hStep : degreeGateSetStep mask g.toFinset t=g.toFinset := by simp [degreeGateSetStep,hM]
      change degreeGateSetScan mask A (degreeGateSetStep mask g.toFinset t)=_
      rw [hStep,ih g hg]
      simp [hM]
    · by_cases ht : Eligible g t
      · have hStep : degreeGateSetStep mask g.toFinset t=(removeOffer g t).toFinset := by
          rw [degree_gate_set_remove g hg]
          simp [degreeGateSetStep,hM,(degree_gate_set_eligible g t).mpr ht]
        change degreeGateSetScan mask A (degreeGateSetStep mask g.toFinset t)=_
        rw [hStep,ih _ (remove_nodup hg t)]
        simp [hM,scan,ht]
      · have hSub : ¬t.edges.toFinset⊆g.toFinset := fun h=>
          ht ((degree_gate_set_eligible g t).mp h)
        have hStep : degreeGateSetStep mask g.toFinset t=g.toFinset := by simp [degreeGateSetStep,hM,hSub]
        change degreeGateSetScan mask A (degreeGateSetStep mask g.toFinset t)=_
        rw [hStep,ih g hg]
        simp [hM,scan,ht]

theorem degree_gate_setstep_support (mask : Offer→Bool) (t : Offer) (V L R : Finset Edge)
    (hEq : ∀ e∈V,(e∈L↔e∈R)) (hV : mask t=true → t.edges.toFinset⊆V) :
    ∀ e∈V,(e∈degreeGateSetStep mask L t↔e∈degreeGateSetStep mask R t) := by
  intro e he
  cases h : mask t
  · simp [degreeGateSetStep,h,hEq e he]
  · have hE : t.edges.toFinset⊆L↔t.edges.toFinset⊆R := by
      constructor <;> intro hsub j hj
      · exact (hEq j (hV h hj)).mp (hsub hj)
      · exact (hEq j (hV h hj)).mpr (hsub hj)
    by_cases hLR : t.edges.toFinset⊆L
    · simp [degreeGateSetStep,h,hLR,hE.mp hLR,Finset.mem_sdiff,hEq e he]
    · have hRL : ¬t.edges.toFinset⊆R := fun z=>hLR (hE.mpr z)
      simp [degreeGateSetStep,h,hLR,hRL,hEq e he]

theorem degree_gate_setscan_support (mask : Offer→Bool) (A : List Offer) (V L R : Finset Edge)
    (hEq : ∀ e∈V,(e∈L↔e∈R))
    (hV : ∀ t∈A,mask t=true → t.edges.toFinset⊆V) :
    ∀ e∈V,(e∈degreeGateSetScan mask A L↔e∈degreeGateSetScan mask A R) := by
  induction A generalizing L R with
  | nil => exact hEq
  | cons t A ih =>
    exact ih _ _ (degree_gate_setstep_support mask t V L R hEq (hV t (by simp)))
      (fun u hu=>hV u (by simp [hu]))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
