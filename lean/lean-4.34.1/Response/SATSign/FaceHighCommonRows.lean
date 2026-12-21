module

public import Response.SATSign.FaceHighAdjacent
@[expose] public section

namespace Response.SATSign
open Set Finset Filter Topology MeasureTheory

/-- Infinite-column common-warning bound. Only the *reference row* needs
a separate square-summability proof; monotone rows give all other
products their summability by domination. -/
theorem highCommonWarning_tsum (x : ℕ→ℕ→ℝ) (p q : ℕ→ℝ)
    {H B : ℝ} (hH : 0<H) (J : ℕ)
    (hH0 : HasSum (fun t=>x 0 t^2) H)
    (hx : ∀ j t,0≤x j t) (hm : ∀ j t,x (j+1) t≤x j t)
    (hd : ∀ j t,x (j+1) t-x (j+2) t≤x 1 t-x 2 t)
    (hp : ∀ j,0≤p j) (hq : ∀ j,0≤q j)
    (hcommon : ∀ j t,p j*x 0 t≤x j t)
    (hexcess : ∀ j,q j≤∑' t,(x j t-p j*x 0 t)*x 0 t)
    (hbudget : ∀ N,(∑ t∈range N,(x 0 t*x 1 t+(∑ j∈range (J+1),x (j+1) t*x (j+2) t)))≤B) :
    H*p 1+q 1+(p 1*(H*p 2+q 2)+p 2*q 1)/2+
        (∑ j∈range J,(H*p (j+2)+q (j+2))^2/H) ≤B := by
  let Hn (n : ℕ) := ∑ t∈range n,x 0 t^2
  let Q (j n : ℕ) := min (q j) (∑ t∈range n,(x j t-p j*x 0 t)*x 0 t)
  have hHT : Tendsto Hn atTop (𝓝 H) := hH0.tendsto_sum_nat
  have hQnon (j t : ℕ) : 0≤(x j t-p j*x 0 t)*x 0 t :=
    mul_nonneg (sub_nonneg.2 (hcommon j t)) (hx 0 t)
  have hzero : ∀ j t,x j t≤x 0 t := by
    intro j t
    exact (antitone_nat_of_succ_le (f:=fun i=>x i t) (fun i=>hm i t)) (Nat.zero_le j)
  have hQ (j : ℕ) : Tendsto (Q j) atTop (𝓝 (q j)) := by
    have I : Summable (fun t=>(x j t-p j*x 0 t)*x 0 t) :=
      hH0.summable.of_nonneg_of_le (hQnon j) fun t => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hzero j t,mul_nonneg (hp j) (hx 0 t)]) (hx 0 t)
    simpa only [min_eq_left (hexcess j)] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>q j) atTop (𝓝 (q j))).min I.hasSum.tendsto_sum_nat
  have hHQ (j : ℕ) : Tendsto (fun N=>Hn N*p j+Q j N) atTop (𝓝 (H*p j+q j)) :=
    (hHT.mul tendsto_const_nhds).add (hQ j)
  have hST : Tendsto (fun N=>∑ j∈range J,(Hn N*p (j+2)+Q (j+2) N)^2/Hn N) atTop
      (𝓝 (∑ j∈range J,(H*p (j+2)+q (j+2))^2/H)) :=
    tendsto_finsetSum _ fun j _=> ((hHQ (j+2)).pow 2).div hHT hH.ne'
  have hCT : Tendsto (fun N=>(p 1*(Hn N*p 2+Q 2 N)+p 2*Q 1 N)/2) atTop
      (𝓝 ((p 1*(H*p 2+q 2)+p 2*q 1)/2)) :=
    ((tendsto_const_nhds.mul (hHQ 2)).add (tendsto_const_nhds.mul (hQ 1))).div_const _
  apply le_of_tendsto (((hHQ 1).add hCT).add hST)
  filter_upwards [hHT.eventually_const_lt hH] with N hN
  exact highCommonWarning_rows (range N) x p (fun j=>Q j N) hN J rfl hx hm hd hp
    (fun j => le_min (hq j) (Finset.sum_nonneg fun t _=>hQnon j t))
    hcommon (fun _=>min_le_right _ _) (hbudget N)

/-- The row and decreasing-difference hypotheses come from two successive
nonnegative moments of the same survival pair. The integral wrapper is
independent of the choice of Poisson construction. -/
noncomputable def highWarningRow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A a : α→ℝ) (j t : ℕ) : ℝ :=
  ∫ u,A u*(1-A u)^j*(1-a u)^t ∂μ

theorem highWarningRow_order {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A a : α→ℝ) (hA : ∀ᵐ u ∂μ,A u∈Icc (0:ℝ) 1)
    (ha : ∀ᵐ u ∂μ,a u∈Icc (0:ℝ) 1)
    (hI : ∀ j t,Integrable (fun u=>A u*(1-A u)^j*(1-a u)^t) μ) :
    let x := highWarningRow μ A a
    (∀ j t,0≤x j t) ∧ (∀ j t,x (j+1) t≤x j t) ∧
      (∀ j t,x (j+1) t-x (j+2) t≤x 1 t-x 2 t) := by
  dsimp only
  constructor
  · intro j t
    apply integral_nonneg_of_ae
    filter_upwards [hA,ha] with u hu hv
    exact mul_nonneg (mul_nonneg hu.1 (pow_nonneg (sub_nonneg.2 hu.2) _)) (pow_nonneg (sub_nonneg.2 hv.2) _)
  constructor
  · intro j t
    apply integral_mono_ae (hI (j+1) t) (hI j t)
    filter_upwards [hA,ha] with u hu hv
    rw [pow_succ _ j]
    have hP : 0≤A u*(1-A u)^j := mul_nonneg hu.1 (pow_nonneg (sub_nonneg.2 hu.2) _)
    have hr := mul_le_of_le_one_right hP (by linarith only [hu.1] : 1-A u≤1)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_nonneg (sub_nonneg.2 hv.2) _)
  · intro j t
    unfold highWarningRow
    rw [← integral_sub (hI (j+1) t) (hI (j+2) t),← integral_sub (hI 1 t) (hI 2 t)]
    apply integral_mono_ae ((hI _ t).sub (hI _ t)) ((hI 1 t).sub (hI 2 t))
    filter_upwards [hA,ha] with u hu hv
    have hbase : 0≤1-A u := sub_nonneg.2 hu.2
    have htot : 0≤(A u)^2*(1-A u)*(1-a u)^t :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hbase) (pow_nonneg (sub_nonneg.2 hv.2) _)
    simp only [pow_succ' _ j,pow_succ' _ (j+1),pow_one,pow_succ' _ 1,Pi.sub_apply]
    have h := mul_le_of_le_one_right htot (pow_le_one₀ hbase (by linarith only [hu.1]) (n:=j))
    nlinarith only [h]

end Response.SATSign
