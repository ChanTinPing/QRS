module

public import TrueFourCycleHigherOffLeastSelector
public import TrueFourCycleHigherOffLiteralBirthSplit
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem higher_off_birth_log_extra_card {m : ℕ} (L : BirthLog m) :
    L.extra.card=(within L.enrolled L.host).card-(L.seed.card+2*m) := by
  have hCard : (birthResources L.label L.parent).card=m*2 := by
    unfold birthResources
    rw [Finset.card_image_of_injective _ L.birth_code_injective,
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have hDis : Disjoint L.seed (birthResources L.label L.parent) := by
    apply Finset.disjoint_left.mpr
    intro e hSeed hBirth
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hBirth
    exact (birth_label_not_initial L i) (seed_endpoints_initial L hSeed (by simp))
  have hOrd : L.ordinary.card=L.seed.card+2*m := by
    unfold BirthLog.ordinary
    rw [Finset.card_union_of_disjoint hDis,hCard,Nat.mul_comm m 2]
  unfold BirthLog.extra
  rw [Finset.card_sdiff_of_subset L.ordinaryWithin,hOrd]

theorem higher_off_birth_log_enrolled_card {m : ℕ} (L : BirthLog m) :
    L.enrolled.card=L.initial.card+m := by
  have hDis : Disjoint L.initial (Finset.univ.image L.label) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx'
    exact (birth_label_not_initial L i) hx
  unfold BirthLog.enrolled
  rw [Finset.card_union_of_disjoint hDis,
    Finset.card_image_of_injective _ L.labelInj,Finset.card_univ,Fintype.card_fin]

/-- The low-excess *event* is invariant even when the two replica
scans change the ordering of first birth marks. Only the enrolled
vertex set is needed, not equality of the two birth logs. -/
theorem higher_off_same_enrollment_same_excess {m k : ℕ} (L : BirthLog m) (Q : BirthLog k)
    (hHost : L.host=Q.host) (hSeed : L.seed=Q.seed) (hInit : L.initial=Q.initial)
    (hEnr : L.enrolled=Q.enrolled) :
    L.extra.card=Q.extra.card := by
  have hL := higher_off_birth_log_enrolled_card L
  have hQ := higher_off_birth_log_enrolled_card Q
  rw [hEnr,hInit,hQ] at hL
  have hm : m=k := by omega
  rw [higher_off_birth_log_extra_card L,higher_off_birth_log_extra_card Q,
    hEnr,hHost,hSeed,hm]

#print axioms higher_off_same_enrollment_same_excess
end
end JSP960.TrueFourCycle
