module

public import TrueFourCycleIndependentOffNativeMultipleRepeatActualChart
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Enumerate exactly the chosen pinned slots. In particular this
does not sum over all Boolean words in the completion length. -/
def offNativeRepeatSlots (d : ℕ) (B : Finset (Fin d)) : List DegreeGateCompletionSlot :=
  List.ofFn (fun i : Fin d => if i∈B then .repeated else .fresh)

def offNativeRepeatTagRoster (d r : ℕ) : Finset (List DegreeGateCompletionSlot) :=
  ((univ : Finset (Fin d)).powersetCard r).image (offNativeRepeatSlots d)

theorem off_native_repeat_tag_roster_card (d r : ℕ) :
    (offNativeRepeatTagRoster d r).card ≤ Nat.choose d r := by
  unfold offNativeRepeatTagRoster
  exact card_image_le.trans (by simp)

theorem off_native_repeat_tag_roster_mem
    (Q : List DegreeGateCompletionSlot) (d r : ℕ)
    (hd : Q.length=d) (hr : Q.count .repeated=r)
    (hFixed : ∀ q∈Q, q=.repeated ∨ q=.fresh) :
    Q∈offNativeRepeatTagRoster d r := by
  classical
  subst d
  let B := (univ : Finset (Fin Q.length)).filter fun i=>Q[i.val]=.repeated
  have hFn : List.ofFn (fun i : Fin Q.length => Q[i.val])=Q := by
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp
  have hB : B.card=r := by
    have hList : (List.ofFn (fun i : Fin Q.length => Q[i.val])).count .repeated=r := by
      rw [hFn,hr]
    rw [←hList]
    rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    have hFilter : ((List.finRange Q.length).filter
        (fun i=>Q[i.val]==DegreeGateCompletionSlot.repeated)).toFinset=B := by
      ext i
      simp [B]
    rw [←hFilter,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    rfl
  have hQ : offNativeRepeatSlots Q.length B=Q := by
    unfold offNativeRepeatSlots
    refine Eq.trans ?_ hFn
    apply congrArg List.ofFn
    funext i
    have h := hFixed Q[i.val] (List.getElem_mem i.isLt)
    rcases h with h|h <;> simp [B,h]
  exact mem_image.mpr ⟨B,mem_powersetCard.mpr ⟨subset_univ _,hB⟩,hQ⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
