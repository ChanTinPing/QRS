module

public import TrueFourCycleLongInjectiveEndpointRepeat
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def longInjectiveEndpointClean (m : ℕ) (Old : Finset I) (f : Fin m→I) : Prop :=
  Function.Injective f ∧ ∀ i,f i∉Old

/-- Small return/forbidden losses are relative to the *anchored*
mixed entry bound. The allowed return from final to initial
endpoint is not charged as an internal repeat. -/
theorem longInjective_endpoint_clean_lower_window (K : Matrix I I ℝ)
    (hK : ∀ m x y,0≤(K^m) x y)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (q m : ℕ) (hq : 2*q≤m+1) (x z : I) (Old : Finset I)
    (hShort : ∀ p>0,p ≤ m+1 → ∀ s t,(K^p) s t≤A)
    (hLong : ∀ p≥q,p ≤ m+1 → ∀ s t,(K^p) s t≤B) :
    (K^(m+1)) x z -
      (∑ f : Fin m→I,(if longInjectiveEndpointClean m Old f
        then longInjectiveEndpointWord K m x z f else 0)) ≤
      ((m:ℝ)^2 + (m:ℝ)*Old.card)*(A*B) := by
  classical
  let J := (Fin m×Fin m) ⊕ (Fin m×↥Old)
  let tag (j : J) (f : Fin m→I) : Prop :=
    match j with
    | Sum.inl (i,j) => i.val<j.val ∧ f i=f j
    | Sum.inr (i,p) => f i=p.val
  have hCover (f : Fin m→I) (H : ¬longInjectiveEndpointClean m Old f) :
      ∃ j,tag j f := by
    by_cases h : Function.Injective f
    · have h' : ¬∀ i,f i∉Old := fun h'=>H ⟨h,h'⟩
      push Not at h'
      obtain ⟨i,hi⟩ := h'
      exact ⟨Sum.inr (i,⟨f i,hi⟩),rfl⟩
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨i,j,he,hne⟩ := h
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact ⟨Sum.inl (i,j),hlt,he⟩
      · exact ⟨Sum.inl (j,i),hgt,he.symm⟩
  have hBill (j : J) :
      (∑ f : Fin m→I,(if tag j f then longInjectiveEndpointWord K m x z f else 0))≤A*B := by
    rcases j with ⟨i,j⟩|⟨i,p⟩
    · by_cases h : i.val<j.val
      · simp only [tag,h,true_and,longInjective_endpoint_repeat_exact K m x z i j h]
        have hTime : q≤j.val-i.val ∨ q≤i.val+1+(m-j.val) := by omega
        exact longInjective_anchored_repeat_bill_window K hK A B q x z (i.val+1) (j.val-i.val)
          (m-j.val) (m+1) (by omega) (by omega) hShort hLong (by omega) (by omega) hTime
      · simpa only [tag,h,false_and,ite_false,Finset.sum_const_zero] using mul_nonneg hA hB
    · have hTime : q≤i.val+1 ∨ q≤m-i.val := by omega
      refine le_trans (le_of_eq ?_) (longInjective_anchored_forbidden_bill_window K hK A B q x p.val z
        (i.val+1) (m-i.val) (m+1) (by omega) (by omega) hShort hLong (by omega) (by omega) hTime)
      rw [←longInjective_endpoint_one_pin]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f i=p.val <;> simp [tag,hf]
  have H := longInjective_endpoint_discard K (fun x y=>by simpa using hK 1 x y)
    m x z tag (longInjectiveEndpointClean m Old) hCover (fun _=>A*B) hBill
  simpa [J,Fintype.card_sum,Fintype.card_prod,pow_two,Finset.sum_const,nsmul_eq_mul] using H

theorem longInjective_endpoint_clean_lower (K : Matrix I I ℝ)
    (hK : ∀ m x y,0≤(K^m) x y)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (q m : ℕ) (hq : 2*q≤m+1) (x z : I) (Old : Finset I)
    (hShort : ∀ p>0,∀ s t,(K^p) s t≤A)
    (hLong : ∀ p≥q,∀ s t,(K^p) s t≤B) :
    (K^(m+1)) x z -
      (∑ f : Fin m→I,(if longInjectiveEndpointClean m Old f
        then longInjectiveEndpointWord K m x z f else 0)) ≤
      ((m:ℝ)^2 + (m:ℝ)*Old.card)*(A*B) := by
  exact longInjective_endpoint_clean_lower_window K hK A B hA hB q m hq x z Old
    (fun p hp _ => hShort p hp) (fun p hp _ => hLong p hp)

end
end JSP960.TrueFourCycle
