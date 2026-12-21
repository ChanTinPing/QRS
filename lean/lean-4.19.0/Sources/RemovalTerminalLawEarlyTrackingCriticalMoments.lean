module

public import RemovalTerminalLawEarlyTrackingCritical
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Elementary finite conditional exponential estimate. Negative drift
and the true second moment suffice; no symmetric increments are needed. -/
theorem finite_nonpos_mean_mgf {I : Type*} (A : Finset I) (hA : A.Nonempty)
    (X : I→ℝ) (θ J V : ℝ) (hθ : 0≤θ) (hθJ : θ*J≤1)
    (hJ : ∀ u ∈ A, |X u|≤J)
    (hm : (∑ u ∈ A,X u)/(A.card:ℝ)≤0)
    (hv : (∑ u ∈ A,(X u)^2)/(A.card:ℝ)≤V) :
    (∑ u ∈ A,Real.exp (θ*X u))/(A.card:ℝ)≤Real.exp (θ^2*V) := by
  have hn : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hterm (u : I) (hu : u∈A) :
      Real.exp (θ*X u)≤1+θ*X u+θ^2*(X u)^2 := by
    have hs : |θ*X u|≤1 := by
      rw [abs_mul,abs_of_nonneg hθ]
      exact (mul_le_mul_of_nonneg_left (hJ u hu) hθ).trans hθJ
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
    nlinarith only [he]
  have hsum := div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) hn.le
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    ←Finset.mul_sum,←Finset.mul_sum,add_div,add_div,div_self hn.ne',
    mul_div_assoc,mul_div_assoc] at hsum
  have hmean := mul_nonpos_of_nonneg_of_nonpos hθ hm
  have hvar := mul_le_mul_of_nonneg_left hv (sq_nonneg θ)
  refine hsum.trans ?_
  have hfinal := Real.add_one_le_exp (θ^2*V)
  linarith only [hmean,hvar,hfinal]

/-- A BFL-style actual stopped critical interval stated in true finite
conditional moments. The variance budget can be chosen separately for
each accepted phase. -/
theorem trackingHit_critical_interval_moments (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState→Prop) (score : TrackingState→ℝ)
    (b a J θ : ℝ) (V : ℕ→ℝ) (n : ℕ) (s : TrackingState)
    (hba : b≤a) (hθ : 0≤θ) (hθJ : θ*J≤1) (hV : ∀ i, 0≤V i)
    (hinitial : score s<b)
    (hstep : ∀ z, ¬stop z → z.index<n → b≤score z → score z<a →
      (ordinaryChoices T z.graph F).Nonempty →
      let A := ordinaryChoices T z.graph F;
      let X (u : Offer) := score (trackingNext T F z u)-score z;
      (∀ u ∈ A, |X u|≤J) ∧
      (∑ u ∈ A,X u)/(A.card:ℝ)≤0 ∧
      (∑ u ∈ A,(X u)^2)/(A.card:ℝ)≤V z.index)
    (hjump : ∀ z, ¬stop z → z.index<n → score z<b →
      ∀ u ∈ ordinaryChoices T z.graph F, score (trackingNext T F z u)≤b+J) :
    trackingHit T F (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ a≤score z) n s ≤
      (n:ℝ)*Real.exp (-θ*(a-b-J)+θ^2*(∑ i ∈ Finset.range n,V i)) := by
  rw [Finset.mul_sum]
  refine trackingHit_critical_interval T F stop score b a J θ (fun i => θ^2*V i) n s hba hθ
    (fun i => mul_nonneg (sq_nonneg _) (hV i)) hinitial ?_ hjump
  intro z hz hi hlow hhigh hA
  obtain ⟨hcap,hm,hv⟩ := hstep z hz hi hlow hhigh hA
  exact finite_nonpos_mean_mgf (ordinaryChoices T z.graph F) hA
    (fun u => score (trackingNext T F z u)-score z) θ J (V z.index) hθ hθJ hcap hm hv

end JSP960.RemovalTerminalLaw
