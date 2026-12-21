module

public import Response.Regular.PairTape
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω S V C : Type} {d : ℕ}

theorem event_empty {t : Finset Ω} {μ : Ω → ℝ} {P : Ω → Prop}
    (h : ¬∃ ω ∈ t, P ω) : eventWeight t μ P = 0 := by
  exact sum_eq_zero fun ω hw => ite_eq_right (fun p => h ⟨ω,hw,p⟩)

theorem event_mono {t : Finset Ω} {μ : Ω → ℝ} {P Q : Ω → Prop}
    (nn : ∀ ω ∈ t, 0 ≤ μ ω) (h : ∀ ω ∈ t, P ω → Q ω) :
    eventWeight t μ P ≤ eventWeight t μ Q := by
  refine sum_le_sum fun ω hw => ?_
  split
  next p => rw [ite_eq_left (h ω hw p)]
  next => split <;> first | exact nn ω hw | exact le_rfl

variable [Fintype C] [LinearOrder C] [Fintype V] [DecidableEq V]
    {G : Ω → Net S V} {m : Ω → S → Option C} {h : Ω → V → Option C}
    {T : Ω → V × Fin d ≃ S} {t : Finset Ω} {μ : Ω → ℝ}

theorem fixed_record {p B R J Q : ℝ} (nn : ∀ ω ∈ t, 0 ≤ μ ω)
    (hp : 0 ≤ p) (u : 0 ≤ 1 - Fintype.card C*p)
    (q : 0 ≤ 1 - 2*p) (hz : 0 < Z p (Fintype.card C) d)
    (cap : 1 - Fintype.card C*p + p ≤ (1-2*p)*R)
    (site : (1-2*p)^d / Z p (Fintype.card C) d ≤ B)
    (hr : 0 ≤ R) (hj : 0 ≤ J) (hq : 0 ≤ Q)
    (bound : PairTapeBound t μ G T m p J Q)
    (U : Finset V) (a b : ↥U → C) (F : Finset (Proposal (↥U) d)) :
    eventWeight t μ (recordsEvent G T m h U a b F) ≤
      J * (B^U.card * (R^2*Q)^F.card) := by
  let P := recordsEvent G T m h U a b F
  have hb : 0 ≤ B := le_trans (div_nonneg (pow_nonneg q _) hz.le) site
  by_cases z : ∃ ω ∈ t, P ω
  swap
  · rw [event_empty z]; positivity
  obtain ⟨ω,_,D,E⟩ := z
  have menus := prescribed_tape U a b (fun v => (D.diff v).symm) (slotList F)
    (recordColour a F) hp u q hz cap site hr
  have cnt : (∑ v, (slotList F v).card) = 2 * F.card :=
    slot_count (by rw [← E]; exact D.disjoint_record)
  rw [cnt,pow_mul] at menus
  let W := fun x : V → Fin d → Option C => ∏ v, starLaw p (x v)
  let legal := fun x : V → Fin d → Option C => ∀ v : ↥U, ∀ i,
    x v i ∈ inputMenu (a v) (b v) (slotList F v) (recordColour a F v) i
  let L := fun x σ => P σ ∧ slotTape (G σ) (T σ) (m σ) = x
  rw [mul_pow,← mul_assoc (B^U.card)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right menus (pow_nonneg hq F.card)) hj)
  rw [sum_mul,mul_sum]
  refine event_cover nn univ L (fun σ _ hσ => ⟨_,mem_univ _,hσ,rfl⟩) ?_
  intro x _
  have n : 0 ≤ W x := by
    refine prod_nonneg fun v _ => div_nonneg ?_ hz.le
    split
    · exact prod_nonneg fun i _ => by cases x v i <;> assumption
    · exact le_rfl
  by_cases y : ∃ σ ∈ t, L x σ
  swap
  · rw [event_empty y]
    exact mul_nonneg hj (mul_nonneg (by split <;> first | exact n | exact le_rfl)
      (pow_nonneg hq _))
  obtain ⟨σ,_,⟨H,r⟩,eq⟩ := y
  have hx : legal x := eq ▸ H.tape_menu r
  obtain ⟨inj,diff,_⟩ := H.exposes r
  rw [eq] at diff
  have paid := bound x _ inj diff
  rw [Fintype.card_coe] at paid
  rw [ite_eq_left hx,← mul_assoc]
  refine (event_mono nn ?_).trans paid
  rintro τ _ ⟨⟨Ht,rt⟩,et⟩
  exact ⟨et,(Ht.exposes rt).2.2.2⟩

end Response.Regular
