module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {α : Type} [DecidableEq α] {τ : ℝ}
abbrev Event (α : Type) := Finset α → Prop
abbrev Law (α : Type) := Event α → ℝ

/-- Distribution of the set of positive bits, built one independent bit at a time. -/
inductive Bits (τ : ℝ) : Finset α → Law α → Prop where
  | nil : Bits τ ∅ (fun F => if F ∅ then 1 else 0)
  | step {s : Finset α} {P : Law α} (a : α) (ha : a ∉ s) (h : Bits τ s P) :
      Bits τ (insert a s) (fun F => (1-τ)*P F + τ*P (fun x => F (insert a x)))

variable {s : Finset α} {P : Law α}
theorem bits_exist (τ : ℝ) (s : Finset α) : ∃ P, Bits τ s P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Bits.nil⟩
  | @insert a s ha ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_, Bits.step a ha h⟩

theorem law_mono (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (F G : Event α) (hfg : ∀ x ⊆ s, F x → G x) : P F ≤ P G := by
  induction h generalizing F G with
  | nil => by_cases hf : F ∅
           · simp [hf,hfg _ Subset.rfl hf]
           · simp [hf]; split <;> norm_num
  | @step s P a ha h ih =>
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
      exact ih F G fun x hx => hfg x (hx.trans (subset_insert _ _))
    · apply mul_le_mul_of_nonneg_left _ ht
      exact ih _ _ fun x hx => hfg _ (insert_subset_insert a hx)

def demand (W : Finset α) (F : Event α) : Event α := fun x => W ⊆ x ∧ F x
def decreasing (F : Event α) : Prop := ∀ ⦃x y⦄, x ⊆ y → F y → F x
def avoids (W : Finset α) (F : Event α) : Prop :=
  ∀ a ∈ W, ∀ x, F x → F (insert a x)

theorem law_zero (h : Bits τ s P) (F : Event α)
    (hf : ∀ x ⊆ s, ¬ F x) : P F = 0 := by
  induction h generalizing F with
  | nil => simp [hf _ Subset.rfl]
  | @step s P a ha h ih =>
    have h1 := ih F fun x hx => hf x (hx.trans (subset_insert _ _))
    have h2 := ih (fun x => F (insert a x)) fun x hx => hf _ (insert_subset_insert a hx)
    simp [h1,h2]

theorem law_nonneg (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (F : Event α) : 0 ≤ P F := by
  rw [← law_zero h (fun _ => False) (by simp)]
  exact law_mono h ht hu _ _ (by simp)

/-- Negative correlation with a positive cylinder. Equality holds for a
decreasing event that ignores the forced bits. -/
theorem cylinder (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset α) (hw : W ⊆ s) (F : Event α) (hf : decreasing F) :
    P (demand W F) ≤ τ^W.card * P F ∧
    (avoids W F → P (demand W F) = τ^W.card * P F) := by
  induction h generalizing W F with
  | nil =>
    have : W = ∅ := Finset.subset_empty.mp hw
    subst W
    simp [demand]
  | @step s P a ha h ih =>
    let G : Event α := fun x => F (insert a x)
    have hg : decreasing G := fun _ _ sub => hf (insert_subset_insert a sub)
    have ag : avoids W F → avoids (W.erase a) G := by
      intro hav b hb x hx
      unfold G at *
      rw [insert_comm]
      exact hav _ (mem_of_mem_erase hb) _ hx
    have ws : W.erase a ⊆ s := by
      intro b hb
      exact (mem_insert.mp (hw (mem_of_mem_erase hb))).resolve_left (mem_erase.mp hb).1
    have eq : (fun x => demand W F (insert a x)) = demand (W.erase a) G := by
      funext x
      apply propext
      apply and_congr_left'
      constructor
      · intro h b hb
        exact (mem_insert.mp (h (mem_of_mem_erase hb))).resolve_left (mem_erase.mp hb).1
      · intro h b hb
        by_cases he : b = a
        · exact mem_insert.mpr (.inl he)
        · exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨he,hb⟩)))
    obtain ⟨iy,ey⟩ := ih _ ws G hg
    by_cases aw : a ∈ W
    · have z : P (demand W F) = 0 :=
        law_zero h _ fun _ hx hd => ha (hx (hd.1 aw))
      have le : P G ≤ P F :=
        law_mono h ht hu _ _ fun _ _ => hf (subset_insert _ _)
      have c : W.card = (W.erase a).card + 1 := (card_erase_add_one aw).symm
      change (1-τ)*P (demand W F) + τ*P (fun x => demand W F (insert a x)) ≤
        τ^W.card * ((1-τ)*P F + τ*P G) ∧ _
      constructor
      · rw [eq,z,c,pow_succ,mul_zero,zero_add,mul_comm (τ^_),mul_assoc]
        apply mul_le_mul_of_nonneg_left _ ht
        exact iy.trans (mul_le_mul_of_nonneg_left (by
          nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr le)]) (by positivity))
      · intro hav
        have e : P G = P F := le.antisymm (law_mono h ht hu _ _ fun _ _ => hav a aw _)
        simp only [eq,z,c,pow_succ,ey (ag hav),e,show P (fun x => F (insert a x)) = P F from e]
        ring
    · have e := erase_eq_of_notMem aw
      rw [e] at eq ws iy ey ag
      obtain ⟨ix,ex⟩ := ih _ ws F hf
      constructor
      · simp only [eq]
        nlinarith [mul_le_mul_of_nonneg_left ix (sub_nonneg.mpr hu),
          mul_le_mul_of_nonneg_left iy ht]
      · intro hav
        simp only [eq,ex hav,ey (ag hav)]
        ring

theorem law_union (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (F G : Event α) : P (fun x => F x ∨ G x) ≤ P F + P G := by
  induction h generalizing F G with
  | nil => by_cases hf : F ∅ <;> by_cases hg : G ∅ <;> norm_num [hf,hg]
  | @step s P a ha h ih =>
    have j := ih (fun x => F (insert a x)) (fun x => G (insert a x))
    nlinarith [mul_le_mul_of_nonneg_left (ih F G) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left j ht]

def negative (C : Finset (Finset α)) : Event α :=
  fun x => ∀ U ∈ C, ¬ U ⊆ x

omit [DecidableEq α] in
theorem neg_decreasing (C : Finset (Finset α)) : decreasing (negative C) :=
  fun _ _ h hx U hu sub => hx U hu (sub.trans h)

/-- Union bound under the forced positive query W. Each failed test U
can violate the remaining constraints only if U ∪ W is all active. -/
theorem pay_constraints (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset α) (C : Finset (Finset α)) (F : Event α) :
    P (demand W F) ≤ P (demand W (fun x => F x ∧ negative C x)) +
      ∑ U ∈ C, P (demand (W ∪ U) F) := by
  induction C using Finset.induction_on with
  | empty => simp [negative]
  | @insert U C hU ih =>
    let A := demand W (fun x => F x ∧ negative (insert U C) x)
    let B := demand (W ∪ U) F
    have aux : P (demand W (fun x => F x ∧ negative C x)) ≤ P A + P B := by
      apply le_trans _ (law_union h ht hu A B)
      apply law_mono h ht hu
      rintro x _ ⟨hw,hf,hc⟩
      by_cases sub : U ⊆ x
      · exact .inr ⟨union_subset hw sub,hf⟩
      · refine .inl ⟨hw,hf,?_⟩
        intro V hv
        rcases mem_insert.mp hv with rfl|hv
        · exact sub
        · exact hc _ hv
    rw [sum_insert hU,← add_assoc]
    exact ih.trans (add_le_add_left aux _)

/-- Conditional kernel of §3. F represents constraints disjoint from W.
C lists the remaining constraints and may include containments. -/
theorem conditional_kernel (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset α) (hw : W ⊆ s) (C : Finset (Finset α)) (hc : ∀ U ∈ C, U ⊆ s)
    (F : Event α) (hf : decreasing F) (ha : avoids W F)
    (hp : 0 < P (fun x => F x ∧ negative C x)) :
    let G := fun x => F x ∧ negative C x
    τ^W.card * (1 - ∑ U ∈ C, τ^(U \ W).card) ≤ P (demand W G) / P G ∧
    P (demand W G) / P G ≤ τ^W.card := by
  intro G
  have hg : decreasing G :=
    fun _ _ hxy hy => ⟨hf hxy hy.1, neg_decreasing C hxy hy.2⟩
  refine ⟨?_, (div_le_iff₀ hp).mpr (cylinder h ht hu W hw G hg).1⟩
  have le : P G ≤ P F := law_mono h ht hu G F fun _ _ hx => hx.1
  let R := ∑ U ∈ C, τ^(U \ W).card
  by_cases hr : 1 ≤ R
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht _) (sub_nonpos.mpr hr))
      (div_nonneg (law_nonneg h ht hu _) hp.le)
  have cost : (∑ U ∈ C, P (demand (W ∪ U) F)) ≤ R * (τ^W.card * P F) := by
    unfold R
    rw [sum_mul]
    apply sum_le_sum
    intro U hU
    have l := (cylinder h ht hu (W ∪ U) (union_subset hw (hc U hU)) F hf).1
    have e : (W ∪ U).card = W.card + (U \ W).card := by
      rw [← card_union_of_disjoint (disjoint_sdiff : Disjoint W (U \ W)),
        union_sdiff_self_eq_union]
    rw [e,pow_add] at l
    exact l.trans_eq (by ring)
  have pay := pay_constraints h ht hu W C F
  rw [(cylinder h ht hu W hw F hf).2 ha] at pay
  apply (le_div_iff₀ hp).mpr
  apply le_trans (mul_le_mul_of_nonneg_left le
    (mul_nonneg (pow_nonneg ht _) (sub_nonneg.mpr (le_of_not_ge hr))))
  change τ^W.card * (1-R) * P F ≤ P (demand W (fun x => F x ∧ negative C x))
  linarith only [pay,cost]

/-- Exact version of (3), with arbitrary overlap among past failures. -/
theorem negative_tests (h : Bits τ s P) (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (W : Finset α) (hw : W ⊆ s) (C : Finset (Finset α)) (hc : ∀ U ∈ C, U ⊆ s)
    (hp : 0 < P (negative C)) :
    τ^W.card * (1 - ∑ U ∈ C with ¬ Disjoint U W, τ^(U \ W).card) ≤
      P (demand W (negative C)) / P (negative C) ∧
    P (demand W (negative C)) / P (negative C) ≤ τ^W.card := by
  let A := C.filter fun U => Disjoint U W
  let B := C.filter fun U => ¬ Disjoint U W
  have ha : avoids W (negative A) := by
    intro a haw x hx U hu sub
    apply hx U hu
    intro b hb
    rcases mem_insert.mp (sub hb) with he|he
    · subst b
      exact False.elim (disjoint_left.mp (mem_filter.mp hu).2 hb haw)
    · exact he
  have eq : (fun x => negative A x ∧ negative B x) = negative C := by
    funext x
    apply propext
    constructor
    · rintro ⟨h1,h2⟩ U hu
      by_cases he : Disjoint U W
      · exact h1 _ (mem_filter.mpr ⟨hu,he⟩)
      · exact h2 _ (mem_filter.mpr ⟨hu,he⟩)
    · intro h0
      exact ⟨fun U hu => h0 U (mem_filter.mp hu).1, fun U hu => h0 U (mem_filter.mp hu).1⟩
  have aux := conditional_kernel h ht hu W hw B (fun U hu => hc U (mem_filter.mp hu).1)
    (negative A) (neg_decreasing _) ha (by rw [eq]; exact hp)
  rw [eq] at aux
  exact aux

end Response.Cube
