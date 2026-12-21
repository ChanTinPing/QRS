module

public import CriticalQueryReferenceFIFOProcessedPackage
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def exactBoolMask (S : Finset A) (w : A→Bool) : Prop := ∀ a,w a=true↔a∈S

omit [Fintype B] [DecidableEq B] in
theorem reference_exact_mask_probability (S : Finset A) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    eventProb (bitField (E:=A) q hp hq) (exactBoolMask S) =
      q^S.card*(1-q)^(Fintype.card A-S.card) := by
  classical
  let w (a : A) := decide (a∈S)
  have hW : exactBoolMask S=(·=w) := by
    funext x
    apply propext
    constructor
    · intro h
      funext a
      have he := h a
      cases hx : x a <;> simp_all [w]
    · rintro rfl a
      simp [w]
  rw [hW,eventProb]
  rw [Finset.sum_eq_single w]
  · simp only [if_true,bitField]
    rw [←prod_mul_prod_compl S (fun a => bernWeight q (w a))]
    have h₁ : ∏ a∈S, bernWeight q (w a)=q^S.card := by
      rw [←prod_const]
      exact prod_congr rfl (fun a ha => by simp [bernWeight,w,ha])
    have h₂ : ∏ a∈Sᶜ, bernWeight q (w a)=(1-q)^Sᶜ.card := by
      rw [←prod_const]
      exact prod_congr rfl (fun a ha => by simp [bernWeight,w,(mem_compl.mp ha)])
    rw [h₁,h₂,card_compl]
  · intro a _ ha; simp [ha]
  · simp

omit [Fintype B] [DecidableEq B] in
theorem reference_mark_unmarked_given_row (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    eventProb (bitField (E:=Option A) q hp hq)
      (exactBoolMask ({none} : Finset (Option A))) = q*(1-q)^Fintype.card A := by
  rw [reference_exact_mask_probability,card_singleton,Fintype.card_option]
  simp

omit [Fintype B] [DecidableEq B] in
theorem reference_mark_exactly_one (a : A) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    eventProb (bitField (E:=Option A) q hp hq)
      (exactBoolMask ({none,some a} : Finset (Option A))) =
        q^2*(1-q)^(Fintype.card A-1) := by
  rw [reference_exact_mask_probability,card_insert_of_not_mem (by simp),card_singleton,
    Fintype.card_option,show Fintype.card A+1-(1+1)=Fintype.card A-1 by omega]

omit [Fintype B] [DecidableEq B] in
theorem reference_multitag_probability (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    eventProb (bitField (E:=Option A) q hp hq)
      (fun w => w none=true ∧ ∃ a b : A,a≠b ∧ w (some a)=true ∧ w (some b)=true) ≤
        ((Fintype.card A).choose 2:ℝ)*q^3 := by
  let I := (univ : Finset A).powersetCard 2
  let M (T : Finset A) := insert none (T.image some)
  have hIn : ∀ w : Option A→Bool,
      (w none=true ∧ ∃ a b : A,a≠b ∧ w (some a)=true ∧ w (some b)=true) →
        ∃ T∈I,allPresent (M T) w := by
    rintro w ⟨hn,a,b,hab,ha,hb⟩
    refine ⟨{a,b},mem_powersetCard.mpr ⟨subset_univ _,by simp [hab]⟩,?_⟩
    simp [M,allPresent,hn,ha,hb]
  have hP (T : Finset A) (hT : T∈I) :
      eventProb (bitField (E:=Option A) q hp hq) (allPresent (M T)) = q^3 := by
    rw [eventProb_all_present]
    have hCard : (M T).card=3 := by
      unfold M
      rw [card_insert_of_not_mem (by simp),card_image_of_injective T (Option.some_injective A),
        (mem_powersetCard.mp hT).2]
    rw [hCard]
  calc
    _ ≤ eventProb _ (fun w => ∃ T∈I,allPresent (M T) w) := eventProb_mono _ _ _ hIn
    _ ≤ ∑ T∈I,eventProb _ (allPresent (M T)) := eventProb_union_le _ _ _
    _ = ∑ _T∈I,q^3 := sum_congr rfl hP
    _ = _ := by simp [I,card_powersetCard,nsmul_eq_mul]

end
end JSP960.CriticalQuery.Reference
