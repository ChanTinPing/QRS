module

public import TrueFourCycleNonincidentWeightedPhysicalMargins
public import TrueFourCycleNonincidentNativeConfig
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- Start from the actual physical live suffix. All incident internal
faces have been switched off. Permit exactly the two nonincident
numeric faces if they are actually eligible; the filter inserts none. -/
def nativeNonincidentDoubleMask (full : List Offer) (roots : Finset ℕ)
    (A B : Offer) : List Offer := by
  classical
  exact full.filter (fun U=>decide ((U=A ∨ U=B) ∨ ¬faceVerts U⊆roots))

theorem native_double_mask_one_face
    (full : List Offer) (roots : Finset ℕ) (A B : Offer)
    (hne : A≠B) (hA : faceVerts A⊆roots) (hB : faceVerts B⊆roots) :
    let os := nativeNonincidentDoubleMask full roots A B
    nativeNonincidentMask full roots A=os.filter (fun U=>decide (U≠B)) ∧
      nativeNonincidentMask full roots B=os.filter (fun U=>decide (U≠A)) := by
  classical
  intro os
  unfold os nativeNonincidentDoubleMask nativeNonincidentMask
  simp only [List.filter_filter]
  constructor <;> congr 1 <;> funext T <;>
    by_cases hTA : T=A <;> by_cases hTB : T=B <;> by_cases hF : faceVerts T⊆roots <;>
    simp_all

theorem native_double_mask_off_if_second_absent
    (full : List Offer) (roots : Finset ℕ) (A B : Offer)
    (hne : A≠B) (hA : faceVerts A⊆roots) (hB : faceVerts B⊆roots)
    (hAbsent : B∉full) :
    let os := nativeNonincidentDoubleMask full roots A B
    os=nativeNonincidentMask full roots A ∧
    (os.filter (fun U=>decide (U≠A ∧ U≠B)))=os.filter (fun U=>decide (U≠A)) := by
  classical
  intro os
  have hN : B∉os := by
    intro hh
    exact hAbsent (List.mem_of_mem_filter hh)
  have hF : os.filter (fun U=>decide (U≠B))=os := by
    apply List.filter_eq_self.mpr
    intro U hU
    exact decide_eq_true (fun he=>hN (he ▸ hU))
  refine ⟨((native_double_mask_one_face full roots A B hne hA hB).1.trans hF).symm,?_⟩
  apply List.filter_congr
  intro U hU
  have hUB : U≠B := fun he=>hN (he ▸ hU)
  simp [hUB]

theorem native_double_mask_off_if_neither_present
    (full : List Offer) (roots : Finset ℕ) (A B : Offer) (hA : A∉full) (hB : B∉full) :
    let os := nativeNonincidentDoubleMask full roots A B
    os.filter (fun U=>decide (U≠A ∧ U≠B))=os := by
  classical
  intro os
  apply List.filter_eq_self.mpr
  intro U hU
  have hp : U∈full := List.mem_of_mem_filter hU
  exact decide_eq_true ⟨fun he=>hA (he ▸ hp),fun he=>hB (he ▸ hp)⟩

end
end JSP960.TrueFourCycle
