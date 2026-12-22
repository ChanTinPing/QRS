module

-- Source draft: no exceptional palette remains on the zero-extra pooled tape.
public import TrueFourCycleHigherOffActualRootIsolation
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem adjacent_zero_extra_actual_pooled_least_root {O C : Type*}
    {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (H : Chronology P seen xs)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) {seed : Finset Edge}
    (_hSeed : seed=within seen g.toFinset)
    (hEnabled : ∀ U∈os,enabled seed U=true)
    (root : Fin 4↪ℕ)
    (active : Finset (Fin 4)) (hActive : active.Nonempty)
    (jobs : Fin 4×Bool→MixedJob O C ℝ) (k : ℕ)
    (hSub : ∀ i∈active,∀ b z,z∈mixedJobTrace P k (jobs (i,b))→z∈xs)
    (hRoot : ∀ i∈active,∀ b,(P.data (jobs (i,b)).root).focus={higherOffPhysicalRim root i})
    (hLive : ∀ i∈active,higherOffPhysicalRim root i∈seed)
    (hSeedSub : seed⊆within seen g.toFinset := by rw [_hSeed])
    :
    let L := H.birthLog P hHost hCanon hSeedSub
    L.extra=∅ →
    let trace := fun i => mixedJobTrace P k (jobs i)
    let pool := fun i => if i∈active then
      higherOffReadTable P.kind trace i false ∪ higherOffReadTable P.kind trace i true else ∅
    ∃ i, higherOffLeastIsolated active pool=some i ∧
      i∈active ∧ (∀ j∈active,j≠i → Disjoint (pool i) (pool j)) := by
  intro L hExtra trace pool
  let extra : Edge := (0,0)
  have hSubExtra : L.extra⊆{extra} := by simp [hExtra]
  have hEmpty (e : Edge) : e ∉ higherOffExceptionalPalette L extra := by
    rintro ⟨U,hAd,hBirth,_⟩
    obtain ⟨f,_,hf⟩ := exceptional_has_extra hAd hBirth
    change f∈L.extra at hf
    rw [hExtra] at hf
    exact (Finset.notMem_empty f) hf
  have hSep : ∀ i∈active,∀ j∈active,j≠i → Disjoint (pool i) (pool j) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro U hU hU'
    have getRead (i : Fin 4) (hi : i∈active) (h : U∈pool i) :
        ∃ b c o, Action.read c o∈mixedJobTrace P k (jobs (i,b)) ∧ P.kind o=U := by
      change U∈(if i∈active then higherOffReadTable P.kind trace i false ∪
        higherOffReadTable P.kind trace i true else ∅) at h
      rw [ite_eq_left hi,Finset.mem_union] at h
      obtain ⟨b,hb⟩ : ∃ b,U∈higherOffReadTable P.kind trace i b :=
        h.elim (fun hh=>⟨false,hh⟩) (fun hh=>⟨true,hh⟩)
      obtain ⟨o,ho,hr⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      obtain ⟨c,hc⟩ := mem_reads_iff.mp ho
      exact ⟨b,c,o,hc,hr⟩
    obtain ⟨b,c,o,ho,hO⟩ := getRead i hi hU
    obtain ⟨b',c',o',ho',hO'⟩ := getRead j hj hU'
    have hAnch (i) (hi : i∈active) (b) :
        ∀ e∈(P.data (jobs (i,b)).root).focus,
          higherOffBirthAnchor L e=higherOffPhysicalRim root i := by
      intro e he
      rw [hRoot i hi b,Finset.mem_singleton] at he
      subst e
      exact higher_off_anchor_seed L (hLive i hi)
    have hI := higher_off_pooled_job_actual_root_palette P H hHost hCanon hSeedSub
      hEnabled (jobs (i,b)) k (hSub i hi b) extra (higherOffPhysicalRim root i) hSubExtra
      (hAnch i hi b) c o ho
    have hJ := higher_off_pooled_job_actual_root_palette P H hHost hCanon hSeedSub
      hEnabled (jobs (j,b')) k (hSub j hj b') extra (higherOffPhysicalRim root j) hSubExtra
      (hAnch j hj b') c' o' ho'
    have hSharing := higher_off_actual_shared_eager_palette P H hHost hCanon hSeedSub
      (higherOffBirthAnchor L) (higherOffExceptionalPalette L extra) _ _
      (hSub i hi b _ ho) (hSub j hj b' _ ho') (hO.trans hO'.symm) hI hJ
      (fun hReg=>higher_off_registered_face_palette L extra hSubExtra _ hReg
        (hEnabled _ (P.sound c o (higher_off_actual_read_has_registered_focus P H hHost
          hCanon hSeedSub (hSub i hi b _ ho)).1).1))
    rcases hSharing with hEq|hBad
    · exact hne (higher_off_physical_rim_injective root hEq).symm
    · exact hEmpty _ hBad.1
  obtain ⟨i,hi⟩ := hActive
  have hN : (higherOffIsolated active pool).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨hi,fun j hj hne=>hSep i hi j hj hne⟩⟩
  let r := (higherOffIsolated active pool).min' hN
  have hR : higherOffLeastIsolated active pool=some r := by
    unfold higherOffLeastIsolated
    rw [dite_eq_left hN]
  exact ⟨r,hR,higher_off_least_isolated_spec active pool hR⟩

#print axioms adjacent_zero_extra_actual_pooled_least_root
end
end JSP960.TrueFourCycle
