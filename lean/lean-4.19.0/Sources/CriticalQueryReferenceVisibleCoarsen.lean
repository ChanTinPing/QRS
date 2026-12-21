module

public import CriticalQueryReferenceFIFOVisibleLedger
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section

theorem reference_report_only_slot_sizes {A B J : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
    (bin₁ : A→J) (bin₂ : B→J)
    (hSize : ∀ j,referenceSlotSize bin₁ j=referenceSlotSize bin₂ j)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) (W m : ℕ) :
    referenceVisibleReportLaw bin₁ q hp hq W m=referenceVisibleReportLaw bin₂ q hp hq W m := by
  have hC : (Fintype.card A:ℝ)=(Fintype.card B:ℝ) := by
    rw [←referenceSlotSize_sum bin₁,←referenceSlotSize_sum bin₂]
    exact sum_congr rfl (fun j _ => hSize j)
  have hAB : Fintype.card A=Fintype.card B := by exact_mod_cast hC
  have hS (j : J) : referenceBirthColorRates bin₁ q hp hq (some j)=
      referenceBirthColorRates bin₂ q hp hq (some j) := by
    rw [referenceBirthColorRates_exact_mark,referenceBirthColorRates_exact_mark,hSize,hAB]
  have H₁ := referenceBirthColorRates_sum bin₁ q hp hq
  have H₂ := referenceBirthColorRates_sum bin₂ q hp hq
  rw [Fintype.sum_option] at H₁ H₂
  simp_rw [hS] at H₁
  have hNone : referenceBirthColorRates bin₁ q hp hq none=
      referenceBirthColorRates bin₂ q hp hq none := by linarith
  have hRate : referenceBirthColorRates bin₁ q hp hq=referenceBirthColorRates bin₂ q hp hq := by
    funext j
    cases j
    · exact hNone
    · exact hS _
  have hLaw : referenceCategorical (referenceBirthColorRates bin₁ q hp hq)
        (referenceBirthColorRates_nonneg bin₁ q hp hq)
        ((referenceBirthColorRates_sum bin₁ q hp hq).trans_le hq) =
      referenceCategorical (referenceBirthColorRates bin₂ q hp hq)
        (referenceBirthColorRates_nonneg bin₂ q hp hq)
        ((referenceBirthColorRates_sum bin₂ q hp hq).trans_le hq) := by
    apply eqLaw_of_mass
    funext z
    cases z with
    | none =>
      change (1-∑ j,referenceBirthColorRates bin₁ q hp hq j)=
        1-∑ j,referenceBirthColorRates bin₂ q hp hq j
      rw [hRate]
    | some j => exact congrFun hRate j
  rw [referenceVisibleReportLaw_exact,referenceVisibleReportLaw_exact,hLaw]

/-- A finer exact conditional row kernel which depends only on a coarse
observable history is still that kernel after discarding the fine tape.
No hidden labels are supplied to the resulting visible scheduler. -/
theorem reference_visible_coarsen_exact {Ω A B C : Type*} [Fintype Ω] [DecidableEq A]
    [DecidableEq B] [Fintype C]
    (p : FiniteLaw Ω) (fine : Ω→A) (vis : A→B) (f : Ω→C) (K : B→FiniteLaw C)
    (h : ∀ a E,eventProb p (fun x => fine x=a ∧ E (f x)) =
      eventProb p (fun x => fine x=a) * eventProb (K (vis a)) E)
    (b : B) (E : C→Prop) :
    eventProb p (fun x => vis (fine x)=b ∧ E (f x)) =
      eventProb p (fun x => vis (fine x)=b) * eventProb (K b) E := by
  classical
  let U := (univ : Finset Ω).filter (fun x => vis (fine x)=b)
  let A₀ := U.image fine
  have hMaps : ∀ x∈U,fine x∈A₀ := fun x hx => mem_image_of_mem fine hx
  have hFilt (a : A) (ha : a∈A₀) :
      U.filter (fun x => fine x=a)=univ.filter (fun x => fine x=a) := by
    obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
    have hb : vis a=b := by rw [←hxa]; exact (mem_filter.mp hx).2
    ext y
    simp only [U,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun he => ⟨he.symm ▸ hb,he⟩⟩
  have hAtoB (a : A) (ha : a∈A₀) : vis a=b := by
    obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
    rw [←hxa]
    exact (mem_filter.mp hx).2
  have h₁ : eventProb p (fun x => vis (fine x)=b ∧ E (f x)) =
      ∑ x∈U, if E (f x) then p.mass x else 0 := by
    rw [eventProb,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : vis (fine x)=b <;> by_cases hE : E (f x) <;> simp [hx,hE]
  have h₂ : eventProb p (fun x => vis (fine x)=b)=∑ x∈U,p.mass x := by
    rw [eventProb,sum_filter]
    exact sum_congr rfl (fun x _ => by by_cases hx : vis (fine x)=b <;> simp [hx,U])
  rw [h₁,h₂,←sum_fiberwise_of_maps_to hMaps,←sum_fiberwise_of_maps_to hMaps,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [hFilt a ha]
  have h₃ : eventProb p (fun x => fine x=a ∧ E (f x)) =
      ∑ x∈univ.filter (fun x => fine x=a), if E (f x) then p.mass x else 0 := by
    rw [eventProb,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : fine x=a <;> by_cases hE : E (f x) <;> simp [hx,hE]
  rw [←h₃,h a E,hAtoB a ha]
  congr 1
  rw [eventProb,sum_filter]
  exact sum_congr rfl (fun x _ => by by_cases hx : fine x=a <;> simp [hx])

end
end JSP960.CriticalQuery.Reference
