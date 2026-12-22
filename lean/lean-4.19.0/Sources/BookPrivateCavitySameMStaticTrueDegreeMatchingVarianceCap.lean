module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingReplayLaw
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery JSP960.CriticalQuery.Predictable
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

theorem linkScheduleMean_unconditional_step (pay : Finset V→ℝ)
    (r : List ((V×V)×ℝ)) (S : Finset V) (e : V×V) (β : ℝ) :
    linkScheduleMean pay ((e,β)::r) S=
      (1-β)*linkScheduleMean pay r S+β*linkScheduleMean pay r (linkMatchStep S e) := by
  rw [linkScheduleMean_cons]
  by_cases h : e.1∈S ∧ e.2∈S
  · simp [linkMatchStep,afterLinkPair,h]
  · simp only [linkMatchStep,ite_eq_right h]
    ring

theorem linkScheduleValue_one_tip {S T : Finset V} (h : oneTipApart S T)
    (r : List ((V×V)×ℝ)) (hr : ∀ x∈r,x.1.1≠x.1.2 ∧ 0≤x.2 ∧ x.2≤1) :
    |linkScheduleValue r S-linkScheduleValue r T|≤1 := by
  induction r generalizing S T with
  | nil => exact (oneTipApart_abs_card h).le
  | cons x r ih =>
    obtain ⟨e,β⟩ := x
    obtain ⟨hE,hβ,hβ1⟩ := hr (e,β) (List.mem_cons_self)
    have hR (x : (V×V)×ℝ) (hx : x∈r) := hr x (List.mem_cons_of_mem _ hx)
    have hNo := ih h hR
    have hYes := ih (linkMatchStep_one_tip h e hE) hR
    unfold linkScheduleValue
    rw [linkScheduleMean_unconditional_step,linkScheduleMean_unconditional_step]
    change |(1-β)*linkScheduleValue r S+β*linkScheduleValue r (linkMatchStep S e)-
      ((1-β)*linkScheduleValue r T+β*linkScheduleValue r (linkMatchStep T e))|≤_
    have hEq : (1-β)*linkScheduleValue r S+β*linkScheduleValue r (linkMatchStep S e)-
      ((1-β)*linkScheduleValue r T+β*linkScheduleValue r (linkMatchStep T e)) =
      (1-β)*(linkScheduleValue r S-linkScheduleValue r T)+
      β*(linkScheduleValue r (linkMatchStep S e)-linkScheduleValue r (linkMatchStep T e)) := by ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hβ1),abs_of_nonneg hβ]
    have ha := mul_le_mul_of_nonneg_left hNo (sub_nonneg.mpr hβ1)
    have hb := mul_le_mul_of_nonneg_left hYes hβ
    linarith only [ha,hb]

theorem linkScheduleValue_removed_tip (S : Finset V) (v : V)
    (r : List ((V×V)×ℝ)) (hr : ∀ x∈r,x.1.1≠x.1.2 ∧ 0≤x.2 ∧ x.2≤1) :
    |linkScheduleValue r S-linkScheduleValue r (S.erase v)|≤1 := by
  by_cases hv : v∈S
  · exact linkScheduleValue_one_tip (Or.inl ⟨v,hv,rfl⟩) r hr
  · simp [erase_eq_of_notMem hv]

theorem linkScheduleValue_jump_bound (S : Finset V) (e : V×V)
    (r : List ((V×V)×ℝ)) (hr : ∀ x∈r,x.1.1≠x.1.2 ∧ 0≤x.2 ∧ x.2≤1) :
    |linkJump (linkScheduleValue r) S e|≤2 := by
  let F := linkScheduleValue r
  unfold linkJump afterLinkPair
  rw [abs_sub_comm]
  change |F S-F ((S.erase e.1).erase e.2)|≤_
  rw [show F S-F ((S.erase e.1).erase e.2)=(F S-F (S.erase e.1))+
    (F (S.erase e.1)-F ((S.erase e.1).erase e.2)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [linkScheduleValue_removed_tip S e.1 r hr,linkScheduleValue_removed_tip (S.erase e.1) e.2 r hr]

theorem link_schedule_variance_by_consumed_tips (r : List ((V×V)×ℝ)) (S : Finset V)
    (hr : ∀ x∈r,x.1.1≠x.1.2 ∧ 0≤x.2 ∧ x.2≤1) :
    linkScheduleVariance r S≤2*((S.card:ℝ)-linkScheduleValue r S) := by
  induction r generalizing S with
  | nil => simp [linkScheduleVariance,linkScheduleValue,linkScheduleMean]
  | cons x r ih =>
    obtain ⟨e,β⟩ := x
    obtain ⟨hE,hβ,hβ1⟩ := hr (e,β) (List.mem_cons_self)
    have hR (x : (V×V)×ℝ) (hx : x∈r) := hr x (List.mem_cons_of_mem _ hx)
    rw [link_schedule_exact_variance_innovation]
    have hM : linkScheduleValue ((e,β)::r) S=
      if e.1∈S ∧ e.2∈S then (1-β)*linkScheduleValue r S+
        β*linkScheduleValue r (afterLinkPair S e) else linkScheduleValue r S :=
      linkScheduleMean_cons _ _ _ _ _
    rw [hM]
    by_cases h : e.1∈S ∧ e.2∈S
    · simp only [ite_eq_left h]
      have hCa : (afterLinkPair S e).card+2=S.card := by
        have hA : (S.erase e.1).card+1=S.card := card_erase_add_one h.1
        have hB : ((S.erase e.1).erase e.2).card+1=(S.erase e.1).card :=
          card_erase_add_one (mem_erase.mpr ⟨Ne.symm hE,h.2⟩)
        unfold afterLinkPair
        omega
      have hC : ((afterLinkPair S e).card:ℝ)+2=(S.card:ℝ) := by exact_mod_cast hCa
      have h0 := mul_le_mul_of_nonneg_left (ih S hR) (sub_nonneg.mpr hβ1)
      have h1 := mul_le_mul_of_nonneg_left (ih (afterLinkPair S e) hR) hβ
      have hB := linkScheduleValue_jump_bound S e r hR
      have hB2 : (linkJump (linkScheduleValue r) S e)^2≤4 := by
        have hh := pow_le_pow_left₀ (abs_nonneg _) hB 2
        simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using hh
      have hJ := mul_le_mul_of_nonneg_left hB2 (mul_nonneg hβ (sub_nonneg.mpr hβ1))
      have hJ' : β*(1-β)*(linkJump (linkScheduleValue r) S e)^2≤4*β := by nlinarith only [hJ,sq_nonneg β]
      rw [←hC] at h0 ⊢
      nlinarith only [h0,h1,hJ']
    · simpa only [ite_eq_right h] using ih S hR

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
