module

public import CriticalQueryTrueResidualForestLiftTopFlat
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def forestShadowLabels {F : Finset E→Prop} {m : ℕ} (x : forestLiftRoster F m) :
    Finset (E⊕Fin m) := x.1.val.disjSum x.2

omit [Fintype E] in
theorem forest_shadow_labels_inj {F : Finset E→Prop} {m : ℕ} :
    Function.Injective (forestShadowLabels (F:=F) (m:=m)) := by
  intro x y he
  have hL := congrArg Finset.toLeft he
  have hR := congrArg Finset.toRight he
  simp only [forestShadowLabels,toLeft_disjSum,toRight_disjSum] at hL hR
  exact Prod.ext (Subtype.ext hL) hR

omit [Fintype E] in
theorem forest_shadow_erase (F : Finset E→Prop) (hDC : ∀ x y : Finset E,y⊆x → F x→F y)
    (m : ℕ) (x : ForestLiftTop F m) (i : E⊕Fin m) :
    forestShadowLabels (forestLiftErase F hDC x.val i)=(forestLiftTopLabels x).erase i := by
  ext z
  cases i <;> cases z <;>
    simp [forestShadowLabels,forestLiftTopLabels,forestLiftErase,forestFeasibleErase,mem_erase]

theorem forest_polarized_down_shadow_mass
    (F : Finset E→Prop) (hDC : ∀ x y : Finset E,y⊆x → F x→F y)
    (m : ℕ) (hm0 : 0<m) (x : ForestLiftTop F m) (y : forestLiftRoster F m) :
    (forestPolarizedDown F hDC m hm0 x).mass y =
      if forestShadowLabels y⊆forestLiftTopLabels x ∧ (forestShadowLabels y).card=m-1
      then 1/(m:ℝ) else 0 := by
  classical
  let T := forestLiftTopLabels x
  let S := forestShadowLabels y
  have hT : T.card=m := forest_lift_top_labels_card F m x
  have hErase (i : E⊕Fin m) : forestLiftErase F hDC x.val i=y ↔ T.erase i=S := by
    rw [←forest_shadow_labels_inj.eq_iff,forest_shadow_erase]
  change (∑ i : E⊕Fin m,if forestLiftErase F hDC x.val i=y then
       (if i∈T then 1/(T.card:ℝ) else 0) else 0)=if S⊆T ∧ S.card=m-1 then 1/(m:ℝ) else 0
  simp_rw [hErase,hT]
  by_cases hg : S⊆T ∧ S.card=m-1
  · have hd : (T\S).card=1 := by rw [card_sdiff_of_subset hg.1,hT,hg.2]; omega
    obtain ⟨j,hj⟩ := card_eq_one.mp hd
    have hmem := mem_sdiff.mp (show j∈T\S by rw [hj]; simp)
    have hEq : T.erase j=S := by
      ext i
      simp only [mem_erase]
      constructor
      · intro hi
        by_contra hn
        have hh : i∈T\S := mem_sdiff.mpr ⟨hi.2,hn⟩
        rw [hj] at hh
        exact hi.1 (mem_singleton.mp hh)
      · intro hi
        exact ⟨fun he=>hmem.2 (he ▸ hi),hg.1 hi⟩
    rw [ite_eq_left hg,sum_eq_single j]
    · rw [ite_eq_left hEq,ite_eq_left hmem.1]
    · intro i _ hi
      by_cases hp : T.erase i=S
      · by_cases hit : i∈T
        · have hh : i∈T\S := mem_sdiff.mpr ⟨hit,by rw [←hp]; simp⟩
          rw [hj] at hh
          exact (hi (mem_singleton.mp hh)).elim
        · simp [hit]
      · simp [hp]
    · simp
  · rw [ite_eq_right hg]
    apply sum_eq_zero
    intro i _
    by_cases he : T.erase i=S
    · by_cases hi : i∈T
      · exact (hg ⟨he ▸ erase_subset _ _,by rw [←he,card_erase_of_mem hi,hT]⟩).elim
      · simp [hi]
    · simp [he]

end
end JSP960.CriticalQuery.Predictable

