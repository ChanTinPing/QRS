module

public import TrueFourCycleIndependentOffShortGuardedFieldPayment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Exact unrestricted representation of an admitted native pair
with a prescribed last shared face. Additional physical conditions
can be transported along this equivalence without merging branches. -/
def offShortNativeRawFibre (k : ℕ) (Ok : DegreeGateWord→DegreeGateWord→Prop) :=
  {wv : DegreeGateWord×DegreeGateWord // DegreeGateSharedIndex wv.1 wv.2 k ∧ Ok wv.1 wv.2}

def offShortNativeCutFibre (k : ℕ) (Ok : DegreeGateWord→DegreeGateWord→Prop) :=
  {D : OffShortRawParts // D.earlier.length=k ∧ Ok D.leftWord D.rightWord}

theorem off_short_raw_parts_shared (D : OffShortRawParts) :
    DegreeGateSharedIndex D.leftWord D.rightWord D.earlier.length := by
  have hShared (P L R : DegreeGateWord) (τ : Offer) (f g : Edge) :
      DegreeGateSharedIndex (P ++ (τ,f)::L) (P ++ (τ,g)::R) P.length := by
    have hl : P.length < (P ++ (τ,f)::L).length := by simp
    have hr : P.length < (P ++ (τ,g)::R).length := by simp
    refine ⟨hl,hr,?_⟩
    unfold degreeGateAncestorAt
    dsimp only
    apply Prod.ext
    · simp
    · simp [List.getElem_append_right]
  simpa only [OffShortRawParts.leftWord, OffShortRawParts.rightWord,
    List.append_assoc, List.singleton_append] using
    hShared D.earlier D.left D.right D.terminal D.leftStart D.rightStart

def offShortNativeRawFibreEquiv (k : ℕ) (Ok : DegreeGateWord→DegreeGateWord→Prop) :
    offShortNativeRawFibre k Ok ≃ offShortNativeCutFibre k Ok where
  toFun z := by
    let hz := off_short_native_raw_parts_exist z.val.1 z.val.2 k z.property.1
    refine ⟨Classical.choose hz, (Classical.choose_spec hz).1,?_⟩
    simpa only [(Classical.choose_spec hz).2.1,(Classical.choose_spec hz).2.2] using z.property.2
  invFun D := by
    have hS := off_short_raw_parts_shared D.val
    rw [D.property.1] at hS
    exact ⟨(D.val.leftWord,D.val.rightWord),hS,D.property.2⟩
  left_inv z := by
    apply Subtype.ext
    let hz := off_short_native_raw_parts_exist z.val.1 z.val.2 k z.property.1
    exact Prod.ext (Classical.choose_spec hz).2.1 (Classical.choose_spec hz).2.2
  right_inv D := by
    apply Subtype.ext
    have hS := off_short_raw_parts_shared D.val
    rw [D.property.1] at hS
    let h := off_short_native_raw_parts_exist D.val.leftWord D.val.rightWord k hS
    exact off_short_native_raw_parts_unique (Classical.choose h) D.val
      ((Classical.choose_spec h).1.trans D.property.1.symm)
      (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
