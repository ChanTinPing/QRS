module

public import TrueFourCycleLongInjectiveActualLocalFootprint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_face_supported_by_word (W : DegreeGateWord) (t : Offer)
    (h : t∈W.map Prod.fst) : faceVerts t⊆offRawFaceVerts W := by
  induction W with
  | nil => simp at h
  | cons z W ih =>
    obtain ⟨q,e⟩ := z
    simp only [List.map_cons,List.mem_cons] at h
    rw [offRawFaceVerts]
    rcases h with rfl|h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

theorem longInjective_arm_support_label {u x : ℕ} {as : List ℕ} {A : DegreeGateWord}
    (hRead : longInjectiveArmRead u x as A) {v : ℕ} (hv : v∈offRawFaceVerts A) :
    v=u∨v=x∨v∈as := by
  have H := Finset.mem_union_right ({u,x}:Finset ℕ) hv
  rw [longInjective_physical_arm_footprint u x as A hRead] at H
  simpa using H

/-- A true closing type is not a positive offer on the left arm.
The only potentially nested seam has an empty other arm at this
same starting spoke. For that case the long window makes the last
left label different from its first newly born label. -/
theorem longInjective_local_seam_absent_on_arm
    (u x y : ℕ) (as bs : List ℕ) (A : DegreeGateWord) (τ : Offer) (old : Finset ℕ)
    (hx : x∈old) (hy : y∈old) (hU : ∀ z∈x::as,z≠u)
    (hV : ∀ z∈y::bs,z≠u)
    (hOld : longInjectiveProtectedArms old as bs)
    (hLen : 2≤as.length+bs.length) (hRead : longInjectiveArmRead u x as A)
    (hτ : faceVerts τ={u,longInjectiveArmEnd x as,longInjectiveArmEnd y bs}) :
    τ∉A.map Prod.fst := by
  intro hIn
  have hBX := hV _ (longInjective_arm_end_mem y bs)
  have hMem : longInjectiveArmEnd y bs∈faceVerts τ := by rw [hτ];simp
  have hInWord := longInjective_face_supported_by_word A τ hIn hMem
  have hCases := longInjective_arm_support_label hRead hInWord
  by_cases hb : bs=[]
  · have hLength : 2≤as.length := by simpa [hb] using hLen
    have hY : longInjectiveArmEnd y bs=y := by simp [hb,longInjectiveArmEnd]
    rw [hY] at hCases
    rcases hCases with h|h|h
    · exact hBX (hY.trans h)
    · subst y
      cases as with
      | nil => simp at hLength
      | cons a as =>
        have hAs : as≠[] := by intro h; simp [h] at hLength
        cases A with
        | nil => simp at hIn
        | cons z A =>
          obtain ⟨t,e⟩ := z
          have hS : longInjectiveArmEnd x (a::as)∈as :=
            longInjective_arm_end_mem_tail a as hAs
          simp only [List.map_cons,List.mem_cons] at hIn
          rcases hIn with hFirst|hLater
          · have hT : faceVerts τ={u,x,a} := hFirst.symm ▸ hRead.1
            have hE : longInjectiveArmEnd x (a::as)∈faceVerts τ := by rw [hτ];simp
            rw [hT] at hE
            simp only [mem_insert,mem_singleton] at hE
            rcases hE with h|h|h
            · exact hU _ (longInjective_arm_end_mem x (a::as)) h
            · exact hOld.2.2.1 x (by rw [←h]; exact List.mem_cons_of_mem a hS) hx
            · exact (List.nodup_cons.mp hOld.1).1 (h ▸ hS)
          · have hM := longInjective_face_supported_by_word A τ hLater
              (hY ▸ hMem)
            rcases longInjective_arm_support_label hRead.2.2 hM with h|h|h
            · exact hU x (by simp) h
            · exact hOld.2.2.1 x (by simp [h]) hx
            · exact hOld.2.2.1 x (List.mem_cons_of_mem a h) hx
    · exact hOld.2.2.1 y h hy
  · have hh := longInjective_arm_end_mem_tail y bs hb
    rcases hCases with h|h|h
    · exact hBX h
    · exact hOld.2.2.2.1 _ hh (h.symm ▸ hx)
    · exact List.disjoint_left.mp hOld.2.2.2.2 h hh

theorem longInjective_original_clock_nonnested
    (W V : DegreeGateWord) (τ : Offer) (hne : W≠V)
    (hW : τ∉W.map Prod.fst) (hV : τ∉V.map Prod.fst) :
    ¬DegreeGateClockCone (W,τ) (V,τ) ∧
      ¬DegreeGateClockCone (V,τ) (W,τ) := by
  have side (A B : DegreeGateWord) (hAB : A≠B) (h : τ∉B.map Prod.fst) :
      ¬DegreeGateClockCone (A,τ) (B,τ) := by
    rintro (he|⟨e,he⟩)
    · exact hAB (congrArg Prod.fst he)
    · obtain ⟨D,hD⟩ := he
      apply h
      change A++[(τ,e)]++D=B at hD
      rw [←hD,List.map_append,List.map_append]
      simp
  exact ⟨side W V hne hV,side V W hne.symm hW⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
