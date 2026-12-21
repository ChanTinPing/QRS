module


public import BookPrivateCavitySameMStaticActualPatternL2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology
open Filter
variable {Ω : Type*} [Fintype Ω]

theorem finiteWeightedMean_rescale_centered_L2 (P : Ω→ℝ) (hP : ∀ x,0≤P x) (hMass : ∑ x,P x=1)
    (X : Ω→ℝ) (a b m : ℝ) (ha : 0<a) (hb : 0<b) :
    finiteWeightedMean P (fun x=>(X x/a-m)^2)≤
      2*(b/a)^2*finiteWeightedMean P (fun x=>(X x/b-m)^2)+2*(b/a-1)^2*m^2 := by
  have hPt (x : Ω) : (X x/a-m)^2≤
        (2*(b/a)^2)*(X x/b-m)^2+2*(b/a-1)^2*m^2 := by
      have he : X x/a-m=(b/a)*(X x/b-m)+(b/a-1)*m := by field_simp [ha.ne',hb.ne']; ring
      rw [he]
      nlinarith [sq_nonneg ((b/a)*(X x/b-m)-(b/a-1)*m)]
  unfold finiteWeightedMean
  refine (Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hPt x) (hP x))).trans_eq ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hFirst : ∑ x,P x*(2*(b/a)^2*(X x/b-m)^2)=2*(b/a)^2*∑ x,P x*(X x/b-m)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
  have hSecond : ∑ x,P x*(2*(b/a-1)^2*m^2)=2*(b/a-1)^2*m^2 := by
      rw [←Finset.sum_mul,hMass,one_mul]
  rw [hFirst,hSecond]

theorem outside_host_fifth_scale_ratio (n : ℝ) (hn : 0<n) :
    (n+2)^(5/2:ℝ)/(n^2*Real.sqrt n)=(1+2/n)^(5/2:ℝ) := by
  have he : n^2*Real.sqrt n=n^(5/2:ℝ) := by
    rw [←show n^((2:ℕ):ℝ)=n^2 by rw [Real.rpow_natCast],Real.sqrt_eq_rpow,←Real.rpow_add hn]
    norm_num
  rw [he,←Real.div_rpow (by positivity) hn.le]
  have hne : n≠0 := hn.ne'
  rw [add_div,div_self hne]

theorem outside_host_fifth_ratio_tends_one :
    Tendsto (fun n : ℝ => (n+2)^(5/2:ℝ)/(n^2*Real.sqrt n)) atTop (𝓝 1) := by
  have h := ((tendsto_id.const_div_atTop (2:ℝ)).const_add (1:ℝ)).rpow_const (p:=(5/2:ℝ))
    (Or.inl (by norm_num : (1:ℝ)+0≠0))
  simp only [add_zero,Real.one_rpow] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  exact (outside_host_fifth_scale_ratio n hn).symm

theorem finiteWeightedMean_to_outside_fifth_scale
    {Ω : ℕ→Type*} [∀ i,Fintype (Ω i)]
    (P : ∀ i, Ω i→ℝ) (hP : ∀ i x,0≤P i x) (hMass : ∀ i,∑ x,P i x=1)
    (X : ∀ i,Ω i→ℝ) (n : ℕ→ℝ) (hN : Tendsto n atTop atTop) (m : ℝ)
    (hX : Tendsto (fun i=>finiteWeightedMean (P i) (fun x=>(X i x/(n i+2)^(5/2:ℝ)-m)^2)) atTop (𝓝 0)) :
    Tendsto (fun i=>finiteWeightedMean (P i) (fun x=>(X i x/(n i^2*Real.sqrt (n i))-m)^2)) atTop (𝓝 0) := by
  let r i := (n i+2)^(5/2:ℝ)/(n i^2*Real.sqrt (n i))
  have hR : Tendsto r atTop (𝓝 1) := outside_host_fifth_ratio_tends_one.comp hN
  have hE := ((hR.pow 2).const_mul (2:ℝ)).mul hX
  have hF := ((((hR.const_sub (1:ℝ)).neg).pow 2).const_mul (2:ℝ)).mul_const (m^2)
  simp only [mul_zero,sub_self,neg_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul] at hE hF
  norm_num at hF
  have hU := hE.add hF
  simp only [add_zero] at hU
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
  · filter_upwards with i
    exact Finset.sum_nonneg (fun x _=>mul_nonneg (hP i x) (sq_nonneg _))
  · filter_upwards [hN.eventually_gt_atTop (0:ℝ)] with i hi
    have h := finiteWeightedMean_rescale_centered_L2 (P i) (hP i) (hMass i) (X i)
      (n i^2*Real.sqrt (n i)) ((n i+2)^(5/2:ℝ)) m (by positivity) (by positivity)
    simpa only [r,neg_sub] using h

end JSP960.BookPrivateCavity.SameM

