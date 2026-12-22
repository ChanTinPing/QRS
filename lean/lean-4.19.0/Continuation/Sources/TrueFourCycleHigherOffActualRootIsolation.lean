module

public import BookJointSurvivalZeroCanonical
public import TrueFourCycleHigherOffMeasurableSelector
public import TrueFourCycleHigherOffOriginalGoodPrefix
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_projected_palette_least_root {K : Type*} [DecidableEq K]
    {m : ℕ} (L : BirthLog m) (root : Fin 4↪ℕ)
    (hInit : L.initial=Finset.univ.map root)
    (hSeed : L.seed=within L.initial L.host)
    (extra : Edge) (hExtra : L.extra⊆{extra})
    (active : Finset (Fin 4)) (hActive : active∈higherOrOppositeRims)
    (pool : Fin 4→Finset K) (hInactive : ∀ i∉active,pool i=∅)
    (hShared : ∀ i∈active,∀ j∈active, i≠j → ∀ k∈pool i,k∈pool j →
      higherPaletteStep (higherOffExceptionalPalette L extra)
        (higherOffPhysicalRim root i) (higherOffPhysicalRim root j)) :
    ∃ i, higherOffLeastIsolated active pool=some i ∧
      i∈active ∧ (∀ j∈active,j≠i → Disjoint (pool i) (pool j)) := by
  let block := higherOffActualRimPalette L root extra
  have hBlock := higher_off_actual_low_rim_palette_adjacent L root hInit hSeed extra hExtra
  have hSep : ∀ i∉block,∀ j,j≠i → Disjoint (pool i) (pool j) := by
    intro i hi j hj
    by_cases hI : i∈active
    · by_cases hJ : j∈active
      · apply Finset.disjoint_left.mpr
        intro k hk hkj
        rcases hShared i hI j hJ (Ne.symm hj) k hk hkj with he|⟨hBi,hBj⟩
        · exact hj ((higher_off_physical_rim_injective root he).symm)
        · exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hBi⟩)
      · rw [hInactive j hJ]; exact Finset.disjoint_empty_right _
    · rw [hInactive i hI]; exact Finset.disjoint_empty_left _
  obtain ⟨i,hi,hDis⟩ := higher_off_has_isolated_root active block pool hActive
    hBlock.1 hBlock.2 hSep
  have hN : (higherOffIsolated active pool).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨hi,hDis⟩⟩
  let r := (higherOffIsolated active pool).min' hN
  have hR : higherOffLeastIsolated active pool=some r := by
    unfold higherOffLeastIsolated
    rw [dite_eq_left hN]
  exact ⟨r,hR,higher_off_least_isolated_spec active pool hR⟩

theorem higher_off_actual_pooled_least_root {O C : Type*}
    {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (H : Chronology P seen xs)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) {seed : Finset Edge}
    (hSeed : seed=within seen g.toFinset)
    (hEnabled : ∀ U∈os,enabled seed U=true)
    (root : Fin 4↪ℕ) (hRootSet : seen=Finset.univ.map root)
    (active : Finset (Fin 4)) (hActive : active∈higherOrOppositeRims)
    (jobs : Fin 4×Bool→MixedJob O C ℝ) (k : ℕ)
    (hSub : ∀ i∈active,∀ b z,z∈mixedJobTrace P k (jobs (i,b))→z∈xs)
    (hRoot : ∀ i∈active,∀ b,(P.data (jobs (i,b)).root).focus={higherOffPhysicalRim root i})
    (hLive : ∀ i∈active,higherOffPhysicalRim root i∈seed)
    (extra : Edge)
    (hSeedSub : seed⊆within seen g.toFinset := by rw [hSeed])
    :
    let L := H.birthLog P hHost hCanon hSeedSub
    (hExtra : L.extra⊆{extra}) →
    let trace := fun i => mixedJobTrace P k (jobs i)
    let pool := fun i => if i∈active then
      higherOffReadTable P.kind trace i false ∪ higherOffReadTable P.kind trace i true else ∅
    ∃ i, higherOffLeastIsolated active pool=some i ∧
      i∈active ∧ (∀ j∈active,j≠i → Disjoint (pool i) (pool j)) := by
  intro L hExtra trace pool
  have hInit : L.initial=Finset.univ.map root := hRootSet
  have hSeed' : L.seed=within L.initial L.host := hSeed
  apply higher_off_projected_palette_least_root L root hInit hSeed' extra hExtra active hActive pool
  · intro i hi
    simp [pool,hi]
  · intro i hi j hj _ U hU hU'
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
      hEnabled (jobs (i,b)) k (hSub i hi b) extra (higherOffPhysicalRim root i) hExtra
      (hAnch i hi b) c o ho
    have hJ := higher_off_pooled_job_actual_root_palette P H hHost hCanon hSeedSub
      hEnabled (jobs (j,b')) k (hSub j hj b') extra (higherOffPhysicalRim root j) hExtra
      (hAnch j hj b') c' o' ho'
    exact higher_off_actual_shared_eager_palette P H hHost hCanon hSeedSub
      (higherOffBirthAnchor L) (higherOffExceptionalPalette L extra) _ _
      (hSub i hi b _ ho) (hSub j hj b' _ ho') (hO.trans hO'.symm) hI hJ
      (fun hReg=>higher_off_registered_face_palette L extra hExtra _ hReg
        (hEnabled _ (P.sound c o (higher_off_actual_read_has_registered_focus P H hHost
          hCanon hSeedSub (hSub i hi b _ ho)).1).1))

#print axioms higher_off_actual_pooled_least_root
#print axioms higher_off_projected_palette_least_root
end
end JSP960.TrueFourCycle
