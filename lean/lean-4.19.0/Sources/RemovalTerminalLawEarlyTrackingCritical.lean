module

public import RemovalTerminalLawEarlyTrackingInduced
public import RemovalTerminalLawEarlyTrackingExtensionLadder
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- Finite critical-interval bound on the actual accepted chain. Only
steps inside the critical band pay the MGF budget. From below the band,
a crossing into it is paid with the entrance overshoot; one factor n
covers all possible attempted entrances without any independence. -/
theorem trackingHit_critical_interval (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState→Prop) (score : TrackingState→ℝ)
    (b a J θ : ℝ) (q : ℕ→ℝ) (n : ℕ) (s : TrackingState)
    (hba : b≤a) (hθ : 0≤θ) (hq : ∀ i, 0≤q i)
    (hinitial : score s<b)
    (hstep : ∀ z, ¬stop z → z.index<n → b≤score z → score z<a →
      (ordinaryChoices T z.graph F).Nonempty →
      (∑ u ∈ ordinaryChoices T z.graph F, Real.exp (θ*(score (trackingNext T F z u)-score z)))/
        ((ordinaryChoices T z.graph F).card:ℝ) ≤ Real.exp (q z.index))
    (hjump : ∀ z, ¬stop z → z.index<n → score z<b →
      ∀ u ∈ ordinaryChoices T z.graph F, score (trackingNext T F z u)≤b+J) :
    trackingHit T F (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ a≤score z) n s ≤
      (n:ℝ)*Real.exp (-θ*(a-b-J)+∑ i ∈ Finset.range n,q i) := by
  classical
  let P (z : TrackingState) := z.index≤n ∧ a≤score z
  let S (z : TrackingState) := (stop z ∨ n≤z.index) ∨ P z
  let B (i : ℕ) := ∑ j ∈ Finset.range i,q j
  let core (z : TrackingState) := Real.exp (θ*score z-B z.index)
  let killed (z : TrackingState) := if b≤score z then core z else 0
  let K := Real.exp (θ*(b+J))
  let f (z : TrackingState) := killed z+((n-z.index:ℕ):ℝ)*K
  let c := Real.exp (-θ*a+B n)
  have hK : 0≤K := Real.exp_nonneg _
  have hB (i : ℕ) : 0≤B i := Finset.sum_nonneg fun j _ => hq j
  have hdom (z : TrackingState) : killed z≤core z := by
    by_cases hc : b≤score z
    · simp [killed,hc]
    · simp [killed,hc,core,Real.exp_nonneg]
  have hnon (z : TrackingState) : 0≤f z := by
    have hk : 0≤killed z := by
      by_cases h : b≤score z <;> simp [killed,h,core,Real.exp_nonneg]
    exact add_nonneg hk (mul_nonneg (Nat.cast_nonneg _) hK)
  have hsup (z : TrackingState) (hz : ¬S z) (hne : (ordinaryChoices T z.graph F).Nonempty) :
      (∑ u ∈ ordinaryChoices T z.graph F, f (trackingNext T F z u))/
          (ordinaryChoices T z.graph F).card ≤ f z := by
    let A := ordinaryChoices T z.graph F
    have hA : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hi : z.index<n := lt_of_not_ge (fun hh => hz (Or.inl (Or.inr hh)))
    have hs : ¬stop z := fun hh => hz (Or.inl (Or.inl hh))
    have hlo : score z<a := lt_of_not_ge (fun hh => hz (Or.inr ⟨hi.le,hh⟩))
    have hrem (u : Offer) : ((n-(trackingNext T F z u).index:ℕ):ℝ)+1 = ((n-z.index:ℕ):ℝ) := by
      change ((n-(z.index+1):ℕ):ℝ)+1 = ((n-z.index:ℕ):ℝ)
      exact_mod_cast (show (n-(z.index+1))+1=(n-z.index) by omega)
    have haven :
        (∑ u ∈ A, f (trackingNext T F z u))/(A.card:ℝ) =
          (∑ u ∈ A, killed (trackingNext T F z u))/(A.card:ℝ)+(((n-z.index:ℕ):ℝ)-1)*K := by
      simp only [f,Finset.sum_add_distrib,add_div]
      congr 1
      have hsum : (∑ u ∈ A, ((n-(trackingNext T F z u).index:ℕ):ℝ)*K) =
          ∑ _u ∈ A, (((n-z.index:ℕ):ℝ)-1)*K := by
        apply Finset.sum_congr rfl
        intro u _
        have he : ((n-(trackingNext T F z u).index:ℕ):ℝ) = ((n-z.index:ℕ):ℝ)-1 := by
          linarith only [hrem u]
        rw [he]
      rw [hsum,Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hA.ne']
    change (∑ u ∈ A, f (trackingNext T F z u))/(A.card:ℝ) ≤ _
    rw [haven]
    change _ ≤ killed z+((n-z.index:ℕ):ℝ)*K
    by_cases hband : b≤score z
    · have hm := hstep z hs hi hband hlo hne
      have hcore (u : Offer) : core (trackingNext T F z u) =
          (core z*Real.exp (-q z.index))*Real.exp (θ*(score (trackingNext T F z u)-score z)) := by
        unfold core
        rw [←Real.exp_add,←Real.exp_add]
        congr 1
        change _ - B (z.index+1) = _
        dsimp only [B]
        rw [Finset.sum_range_succ]
        ring
      have hh : (∑ u ∈ A, killed (trackingNext T F z u))/(A.card:ℝ) ≤ core z := by
        refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hdom _) hA.le).trans ?_
        simp only [hcore]
        rw [←Finset.mul_sum,mul_div_assoc]
        calc
          _ ≤ (core z*Real.exp (-q z.index))*Real.exp (q z.index) :=
            mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          _ = _ := by rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
      rw [show killed z=core z by simp [killed,hband]]
      nlinarith only [hh,hK]
    · have hlow : score z<b := lt_of_not_ge hband
      have hcap (u : Offer) (hu : u∈A) : killed (trackingNext T F z u) ≤ K := by
        refine (hdom _).trans (Real.exp_le_exp.mpr ?_)
        have h := mul_le_mul_of_nonneg_left (hjump z hs hi hlow u hu) hθ
        change θ*score (trackingNext T F z u)-B (trackingNext T F z u).index ≤ θ*(b+J)
        linarith only [h,hB (trackingNext T F z u).index]
      have hh : (∑ u ∈ A, killed (trackingNext T F z u))/(A.card:ℝ) ≤ K := by
        refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hcap) hA.le).trans_eq ?_
        rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hA.ne']
      rw [show killed z=0 by simp [killed,hband]]
      nlinarith only [hh]
  have hb (z : TrackingState) : trackingBit P z≤c*f z := by
    by_cases h : P z
    · have hb' : b≤score z := hba.trans h.2
      have he : 1≤c*core z := by
        simp only [c,core,←Real.exp_add,←Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hbudget : B z.index≤B n := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono h.1) fun i _ _ => hq i
        have hscore := mul_le_mul_of_nonneg_left h.2 hθ
        linarith only [hbudget,hscore]
      have ht : core z≤f z := by
        have hg := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n-z.index)) hK
        simp only [f,killed,hb',ite_true]
        linarith only [hg]
      have hr := he.trans (mul_le_mul_of_nonneg_left ht (show 0≤c by positivity))
      simpa only [trackingBit,h,ite_true] using hr
    · rw [show trackingBit P z=0 by simp [trackingBit,h]]
      exact mul_nonneg (Real.exp_nonneg _) (hnon z)
  change trackingExpect T F S (trackingBit P) n s≤_
  have H := trackingExpect_mono T F S _ _ hb n s
  rw [trackingExpect_scale] at H
  refine H.trans ((mul_le_mul_of_nonneg_left (trackingExpect_super_bound T F S f hsup n s)
    (Real.exp_nonneg _)).trans ?_)
  have hf : f s≤(n:ℝ)*K := by
    have hh : ¬b≤score s := not_le.mpr hinitial
    simp only [f,killed,hh,ite_false,zero_add]
    apply mul_le_mul_of_nonneg_right _ hK
    exact_mod_cast Nat.sub_le n s.index
  refine (mul_le_mul_of_nonneg_left hf (show 0≤c by positivity)).trans_eq ?_
  change c*((n:ℝ)*K)=(n:ℝ)*Real.exp (-θ*(a-b-J)+B n)
  rw [mul_left_comm]
  dsimp [c,K]
  rw [←Real.exp_add]
  congr 2
  ring

end JSP960.RemovalTerminalLaw
