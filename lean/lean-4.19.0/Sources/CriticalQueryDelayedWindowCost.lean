module

public import CriticalQueryIdealPrivateWalks
@[expose] public section

/-! Delayed mark probability debts for a finite late horizon. No
independence between recent raw marks is needed for the h beta² price. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {Ω J : Type*} [Fintype Ω]

theorem finite_recent_union_bound (P : FiniteLaw Ω) (S : Finset J) (e : J→Ω→Prop) :
    probability P (fun x=>∃ j∈S,e j x)≤ ∑ j∈S,probability P (e j) := by
  classical
  unfold probability
  dsimp only
  have hStep (x : Ω) :
      (@ite ℝ (∃ j∈S,e j x) (Classical.propDecidable _) (P.mass x) 0) ≤
        ∑ j∈S,@ite ℝ (e j x) (Classical.propDecidable _) (P.mass x) 0 := by
    by_cases h : ∃ j∈S,e j x
    · obtain ⟨j,hj,hh⟩ := h
      rw [ite_eq_left (show ∃ j∈S,e j x from ⟨j,hj,hh⟩)]
      have hSum := single_le_sum (f:=fun j=>if e j x then P.mass x else 0)
        (fun k _=>by
          change 0≤(if e k x then P.mass x else 0)
          split
          · exact P.nonneg x
          · exact le_rfl) hj
      simpa only [ite_eq_left hh] using hSum
    · rw [ite_eq_right h]
      exact sum_nonneg fun j _=>by split; exact P.nonneg x; exact le_rfl
  exact (sum_le_sum (fun x _=>hStep x)).trans_eq (sum_comm)

theorem finite_recent_union_uniform (P : FiniteLaw Ω) (S : Finset J) (e : J→Ω→Prop)
    (β : ℝ) (h : ∀ j∈S, probability P (e j)≤β) :
    probability P (fun x=>∃ j∈S,e j x)≤(S.card:ℝ)*β := by
  apply (finite_recent_union_bound P S e).trans
  apply (sum_le_sum h).trans_eq
  simp only [sum_const,nsmul_eq_mul]

theorem delayed_endpoint_late_window
    {A H Z : Type*} [Fintype A] [Fintype H] [Fintype Z] [DecidableEq Z]
    (P : FiniteLaw H) (Q : H→FiniteLaw Z) (z0 : Z) (a : H→Z→A→ℝ) (target : A→ℝ)
    (S : Finset J) (e : J→H×Z→Prop)
    (β η : ℝ) (hb : 0≤β) (ha : ∀ h z i,0≤a h z i) (hβ : ∀ h z,(∑ i,a h z i)≤β)
    (hβ1 : β≤1) (ht : ∀ i,0≤target i) (hT : (∑ i,target i)≤1)
    (hBias : ∀ h,hazardL1 (hazardMean (Q h) (a h)) target≤η)
    (hRecent : ∀ z : H×Z,z.2≠z0→∃ j∈S,e j z)
    (hPer : ∀ j∈S, probability (join P Q) (e j)≤β) :
    (∑ h,P.mass h*(∑ z,(Q h).mass z*
      halfMassL1 (categoricalHazard (a h z) (ha h z) ((hβ h z).trans hβ1))
        (categoricalHazard target ht hT)))≤
      η+4*(S.card:ℝ)*β^2 := by
  classical
  have h := delayed_categorical_expected_cost P Q z0 a target β η ha hβ hβ1 ht hT hBias
  have he : (∑ h,P.mass h*(∑ z∈univ.erase z0,(Q h).mass z))=
      probability (join P Q) (fun z=>z.2≠z0) := by
    rw [probability_join]
    apply sum_congr rfl
    intro h _
    unfold probability
    apply congrArg (fun t=>P.mass h*t)
    symm
    dsimp only
    have hz : (univ : Finset Z).erase z0 = univ.filter (fun z=>z≠z0) := by
      ext z
      simp [mem_erase]
    rw [hz,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : z≠z0
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
  rw [he] at h
  have hp := (probability_mono (join P Q) _ _ hRecent).trans
    (finite_recent_union_uniform (join P Q) S e β hPer)
  exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hp (by positivity : 0≤4*β)) _).trans_eq (by ring))

#print axioms delayed_endpoint_late_window
end
end JSP960.CriticalQuery.Predictable
