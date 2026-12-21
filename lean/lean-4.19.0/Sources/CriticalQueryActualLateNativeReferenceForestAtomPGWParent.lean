module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWFrame
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section
private abbrev Mark (W : ℕ) := Option (Fin (W+3))

def NativePGWUniqueParents (s : ℕ) (D : ForestPlantedOrdinalFrame) : Prop :=
  ∀ v, s≤v → v<D.known → ∃! u,(u,v)∈D.parentPairs

theorem native_pgw_unique_parents_step (s : ℕ) (D : ForestPlantedOrdinalFrame) (a : Option ℕ)
    (hP : ForestPlantedOrdinalParentGood s D) (hU : NativePGWUniqueParents s D) :
    NativePGWUniqueParents s (D.step a) := by
  cases a with
  | none => exact hU
  | some c =>
    intro v hs hv
    let N := (range c).image (fun j=>(D.processed,D.known+j))
    change v<D.known+c at hv
    change ∃! u,(u,v)∈D.parentPairs∪N
    have hNew (u : ℕ) (h : (u,v)∈N) : u=D.processed ∧ D.known≤v := by
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact ⟨(congrArg Prod.fst he).symm,by have hh := congrArg Prod.snd he; dsimp at hh; omega⟩
    by_cases ho : v<D.known
    · obtain ⟨u,hu,hu'⟩ := hU v hs ho
      refine ⟨u,mem_union_left _ hu,?_⟩
      intro x hx
      rcases mem_union.mp hx with he|he
      · exact hu' x he
      · exact (not_le_of_gt ho (hNew x he).2).elim
    · have hv' : D.known≤v := le_of_not_gt ho
      refine ⟨D.processed,mem_union_right _ (mem_image.mpr ⟨v-D.known,mem_range.mpr (by omega),?_⟩),?_⟩
      · congr 1
        omega
      · intro x hx
        rcases mem_union.mp hx with he|he
        · exact (ho ((hP.2.2 _ he).2.2)).elim
        · exact (hNew x he).1

theorem native_pgw_path_unique_parent_at (s W : ℕ) (h : List (Mark W))
    (n : ℕ) (tr : Path (Mark W) n)
    (hLeft : (nativePGWFrame s W h).processed+forestPlantedVisibleWidth s W h=(nativePGWFrame s W h).known)
    (hProc : (nativePGWFrame s W h).processed≤h.length)
    (hParent : ForestPlantedOrdinalParentGood s (nativePGWFrame s W h))
    (hUnique : NativePGWUniqueParents s (nativePGWFrame s W h))
    (hGood : nativePgwLiteralTapeGood s W h n tr) :
    NativePGWUniqueParents s (nativePGWFrame s W (finalHistory n h tr)) := by
  induction n generalizing h with
  | zero => exact hUnique
  | succ n ih =>
    rcases tr with ⟨a,tr⟩
    have hA0 (he : a=none) : forestPlantedVisibleWidth s W h=0 := by
      subst a
      exact hGood.1
    have hA1 (he : a≠none) : 0<forestPlantedVisibleWidth s W h := by
      cases a with
      | none => contradiction
      | some a => exact hGood.1.1
    obtain ⟨hL,hP,hPar⟩ := native_pgw_frame_step_valid s W h a hLeft hProc hParent hA0 hA1
    have hU : NativePGWUniqueParents s (nativePGWFrame s W (a::h)) := by
      rw [native_pgw_frame_cons]
      exact native_pgw_unique_parents_step s _ _ hParent hUnique
    exact ih (a::h) tr hL hP hPar hU hGood.2

theorem native_pgw_clean_frame_parent (s W T : ℕ) (tr : Path (Mark W) T)
    (hG : nativePgwLiteralTapeGood s W [] T tr) :
    ForestPlantedOrdinalParentGood s (forestPlantedOrdinalFromTape s W T tr) ∧
    NativePGWUniqueParents s (forestPlantedOrdinalFromTape s W T tr) := by
  have hL : (nativePGWFrame s W []).processed+forestPlantedVisibleWidth s W []=(nativePGWFrame s W []).known := by
    simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty,forestPlantedVisibleWidth]
  have hP : (nativePGWFrame s W []).processed≤([] : List (Mark W)).length := by simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty]
  have hPar : ForestPlantedOrdinalParentGood s (nativePGWFrame s W []) := by
    simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty,ForestPlantedOrdinalParentGood]
  have hU : NativePGWUniqueParents s (nativePGWFrame s W []) := by
    intro v hs hv
    change v<s at hv
    omega
  exact ⟨(native_pgw_frame_path_valid s W [] T tr hL hP hPar hG).2.2,
    native_pgw_path_unique_parent_at s W [] T tr hL hP hPar hU hG⟩

#print axioms native_pgw_clean_frame_parent
end
end JSP960.CriticalQuery.FixedSample
