module

public import TrueFourCycleNativeLongCoreBanRows
public import TrueFourCycleNativeConeNamedRoster
@[expose] public section

/-! In the oriented open path core a spoke can meet its two
neighboring named factors, a rim exactly one, and no other resource
meets any. This supplies the uniform row budget even when the
preplanted path length grows with the physical cutoff. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {L : ℕ}

set_option maxHeartbeats 2400000 in
theorem open_cone_named_rows_card_le_two
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (os : Finset Offer)
    (hCore : ∀ T∈os,faceEdges T⊆seed→∃ j,τ j=T)
    (e : Edge) :
    (incidence (namedOldCoreTypes seed os) e).card≤2 := by
  classical
  let S := (Finset.univ : Finset (Fin L)).filter (fun j=>e∈faceEdges (τ j))
  have hBound : S.card≤2 := by
    by_cases hV : ∃ i,e=coneSpoke v vs i
    · obtain ⟨i,rfl⟩ := hV
      let B := Finset.univ.filter (fun j : Fin L=>i=j.castSucc)
      let C := Finset.univ.filter (fun j : Fin L=>i=j.succ)
      have hK : S⊆B∪C := by
        intro j hj
        have hT := (coneSpoke_incident_gate_iff v vs hv (τ j) i j (hτ j)).mp (Finset.mem_filter.mp hj).2
        simpa only [B,C,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] using hT
      have hB : B.card≤1 := by
        apply Finset.card_le_one.mpr
        intro j hj k hk
        have hEq := (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2
        exact Fin.ext (congrArg (fun x : Fin (L+1)=>x.val) hEq)
      have hC : C.card≤1 := by
        apply Finset.card_le_one.mpr
        intro j hj k hk
        have hEq := (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2
        exact Fin.ext (by have h := congrArg Fin.val hEq; simp at h; exact h)
      exact (Finset.card_le_card hK).trans ((Finset.card_union_le _ _).trans (by omega))
    · have hR (j : Fin L) (hj : j∈S) : e=coneRim vs j := by
        have hh := (Finset.mem_filter.mp hj).2
        rw [coneFace_exact_edges v vs hv (τ j) j (hτ j)] at hh
        rcases Finset.mem_insert.mp hh with hj|hj
        · exact (hV ⟨j.castSucc,hj⟩).elim
        rcases Finset.mem_insert.mp hj with hj|hj
        · exact (hV ⟨j.succ,hj⟩).elim
        · exact Finset.mem_singleton.mp hj
      have hOne : S.card≤1 := Finset.card_le_one.mpr (fun j hj k hk=>
        coneRim_injective vs ((hR j hj).symm.trans (hR k hk)))
      omega
  have hInc : incidence (namedOldCoreTypes seed os) e⊆S.image τ := by
    intro T hT
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hT
    obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hs
    obtain ⟨j,hj⟩ := hCore T ho hs
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm ▸ he⟩,hj⟩
  exact (Finset.card_le_card hInc).trans (Finset.card_image_le.trans hBound)

end
end JSP960.TrueFourCycle

