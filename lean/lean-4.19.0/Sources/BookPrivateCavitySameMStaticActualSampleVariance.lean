module

public import BookPrivateCavitySameMStaticSampleFourSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

noncomputable def rootSampleMass (V : Type*) [Fintype V] [DecidableEq V] (_ : Equiv.Perm V) : ℝ :=
  1/(Fintype.card (Equiv.Perm V):ℝ)

theorem actual_disjoint_root_sample_variance (w : (I×Bool)↪V) (y : (Bool↪V)→ℝ)
    (hI : 0<(Fintype.card I:ℝ)) (hD : 4*Fintype.card V<Fintype.card (Bool↪V))
    (hMean : (∑ i,y i)=0) :
    finiteWeightedMean (rootSampleMass V)
      (fun e=>((∑ i,y (sampledRootPair w e i))/(Fintype.card I:ℝ))^2) ≤
      (1/(Fintype.card I:ℝ)+ (4*Fintype.card V:ℝ)/
        ((Fintype.card (Bool↪V):ℝ)-4*Fintype.card V))*empiricalRootSq y := by
  let d := 4*Fintype.card V
  let c := (d:ℝ)/((Fintype.card (Bool↪V):ℝ)-d)
  let B := empiricalRootSq y
  have hDc : (d:ℝ)<Fintype.card (Bool↪V) := by exact_mod_cast hD
  have hc : 0≤c := div_nonneg (by positivity) (sub_nonneg.mpr hDc.le)
  have hB : 0≤B := by unfold B empiricalRootSq; positivity
  have hMv (g : Equiv.Perm V→ℝ) :
      finiteWeightedMean (rootSampleMass V) g=(∑ e,g e)/(Fintype.card (Equiv.Perm V):ℝ) := by
    unfold finiteWeightedMean rootSampleMass
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  have hCE : c=(4*Fintype.card V:ℝ)/((Fintype.card (Bool↪V):ℝ)-4*Fintype.card V) := by
    simp [c,d,Nat.cast_mul]
  rw [←hCE]
  apply sample_variance_budget_from_pair_marginals _ _ y B c hB hc hI
  · intro i
    rw [hMv]
    exact (sampledRootPair_single_marginal w i (fun p=>(y p)^2)).le
  · intro i j hNe
    rw [hMv,sampledRootPair_double_marginal w i j hNe (fun p q=>y p*y q),
      fourRoot_sum_as_disjoint_pairs (fun p q=>y p*y q)]
    let T := ∑ p : Bool↪V,∑ q∈excludedPairRoster (fun x z=> !badRootOverlap x z) p,y p*y q
    let s := (Fintype.card (Bool↪V):ℝ)*((Fintype.card (Bool↪V):ℝ)-d)
    have hs : 0<s := by
      have hn : 0<(Fintype.card (Bool↪V):ℝ) := (show (0:ℝ)≤(d:ℝ) by positivity).trans_lt hDc
      exact mul_pos hn (sub_pos.mpr hDc)
    have hFour : s≤(Fintype.card ((Bool×Bool)↪V):ℝ) := by
      unfold s d
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using (fourRoot_card_lower (V:=V))
    have h : |T/s|≤c*B :=
      sample_covariance_le_empirical_scale badRootOverlap badRootOverlap_symm d badRootOverlap_card_le hD y hMean
    calc
      _ ≤ |T|/(Fintype.card ((Bool×Bool)↪V):ℝ) :=
        div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |T|/s := div_le_div_of_nonneg_left (abs_nonneg _) hs hFour
      _ = |T/s| := by rw [abs_div,abs_of_pos hs]
      _ ≤ _ := h

end JSP960.BookPrivateCavity.SameM
