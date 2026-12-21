module

public import BookPrivateCavityBFLForwardNoiseStrip
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators Topology

private theorem log_mass_one_step (m : ℝ) (hm : 3<m) :
    3/m≤Real.log m-Real.log (m-3) := by
  have hm0 : 0<m := by linarith
  have hm3 : 0<m-3 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hm3 hm0)
  rw [Real.log_div hm3.ne' hm0.ne',show (m-3)/m-1= -(3/m) by field_simp; ring] at h
  linarith only [h]

/-- Reciprocal accepted-edge mass is bounded by a true harmonic
logarithm; no deterministic clock approximation. -/
theorem bflNoise_harmonic_mass (m₀ : ℝ) (n : ℕ) (h : 0<m₀-3*(n:ℝ)) :
    ∑ i∈Finset.range n,1/(m₀-3*(i:ℝ))≤(Real.log m₀-Real.log (m₀-3*(n:ℝ)))/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at h ⊢
    have hm : 3<m₀-3*(n:ℝ) := by linarith only [h]
    have hI := ih (by linarith only [hm])
    have hS := log_mass_one_step _ hm
    rw [show (m₀-3*(n:ℝ))-3=m₀-3*((n:ℝ)+1) by ring] at hS
    rw [Finset.sum_range_succ]
    rw [show 3/(m₀-3*(n:ℝ))=3*(1/(m₀-3*(n:ℝ))) by ring] at hS
    linarith only [hI,hS]

set_option maxHeartbeats 1200000 in
/-- A fixed positive critical-strip width and any strictly positive
power slack yield a superpolynomial signed-ladder exit estimate. -/
theorem eventually_bflNoise_strip_numeric (M : ℕ) (C gap k ε γ b : ℝ)
    (hC : 0≤C) (hGap : 0<gap) (hk : 0≤k) (hγ : 0≤γ) (hb : 0<b)
    (hSlack : b<2/(M:ℝ)-ε-2*γ) :
    ∀ᶠ N : ℕ in atTop, ∀ (m₀ : ℝ) (n : ℕ),
      n≤N^2 → 0<m₀-3*(n:ℝ) →
      Real.log m₀-Real.log (m₀-3*(n:ℝ))≤Real.log N →
      let θ := (N:ℝ)^b;
      let J := C*(N:ℝ)^(ε+γ-2/(M:ℝ));
      let q (i : ℕ) := 4*θ^2*(C*(N:ℝ)^(ε+2*γ-2/(M:ℝ))/
        (m₀-3*((min i n:ℕ):ℝ)));
      2*θ*J≤1 ∧ (n:ℝ)*Real.exp (-θ*(gap-J)+∑ i∈Finset.range n,q i)≤(N:ℝ)^(-k) := by
  let d := 2/(M:ℝ)-ε-2*γ-b
  have hd : 0<d := by dsimp [d]; linarith
  have hExp1 : 0<d+γ := by linarith
  have hExp2 : 0<2/(M:ℝ)-ε-γ := by linarith only [hSlack,hb,hγ]
  have ht1 := ((tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hExp1) :
    Tendsto (fun N : ℝ => (2*C)*N^(-(d+γ))) atTop (𝓝 ((2*C)*0)))).eventually
      (eventually_le_nhds (show 2*C*0<1 by norm_num))
  have ht2 := ((tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hExp2) :
    Tendsto (fun N : ℝ => C*N^(-(2/(M:ℝ)-ε-γ))) atTop (𝓝 (C*0)))).eventually
      (eventually_le_nhds (show C*0<gap/4 by linarith [mul_zero C]))
  have ht3 := (isLittleO_log_rpow_atTop hd).bound (show 0<gap/(16*(C+1)) by positivity)
  have ht4 := (tendsto_rpow_atTop (show 0<b/2 by linarith)).eventually_ge_atTop (1/gap)
  have ht5 := eventually_side_exponential_small (b/2) 0 (k+2) (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually ht1,
    tendsto_natCast_atTop_atTop.eventually ht2,tendsto_natCast_atTop_atTop.eventually ht3,
    tendsto_natCast_atTop_atTop.eventually ht4,tendsto_natCast_atTop_atTop.eventually ht5]
    with N hN hS hJ hL hR hP
  intro m₀ n hn hm hlog
  let θ := (N:ℝ)^b
  let J := C*(N:ℝ)^(ε+γ-2/(M:ℝ))
  let V := (N:ℝ)^(ε+2*γ-2/(M:ℝ))
  let q (i : ℕ) := 4*θ^2*(C*V/(m₀-3*((min i n:ℕ):ℝ)))
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hNp : (0:ℝ)<N := by linarith
  have hθ : 0<θ := Real.rpow_pos_of_pos hNp _
  have hV : 0<V := Real.rpow_pos_of_pos hNp _
  have hLog0 := Real.log_nonneg hN1
  have hSmall : 2*θ*J≤1 := by
    unfold θ J
    rw [show 2*(N:ℝ)^b*(C*(N:ℝ)^(ε+γ-2/(M:ℝ)))=
      2*C*((N:ℝ)^b*(N:ℝ)^(ε+γ-2/(M:ℝ))) by ring,← Real.rpow_add hNp]
    rw [show b+(ε+γ-2/(M:ℝ))= -(d+γ) by unfold d; ring]
    exact hS
  have hEntrance : J≤gap/4 := by
    unfold J
    rw [show ε+γ-2/(M:ℝ)= -(2/(M:ℝ)-ε-γ) by ring]
    exact hJ
  have hFactor : ∑ i∈Finset.range n,q i =
      4*θ^2*(C*V)*∑ i∈Finset.range n,1/(m₀-3*(i:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold q
    rw [min_eq_left (Finset.mem_range.mp hi).le]
    ring
  have hSum : (∑ i∈Finset.range n,q i)≤θ*gap/4 := by
    rw [hFactor]
    have hHt : (∑ i∈Finset.range n,1/(m₀-3*(i:ℝ)))≤Real.log N := (bflNoise_harmonic_mass m₀ n hm).trans
      ((div_le_div_of_nonneg_right hlog (by norm_num)).trans (by linarith only [hLog0]))
    refine (mul_le_mul_of_nonneg_left hHt (by positivity)).trans ?_
    have hProd : θ*V=(N:ℝ)^(-d) := by
      unfold θ V d
      rw [← Real.rpow_add hNp]
      congr 1
      ring
    rw [Real.norm_of_nonneg hLog0,Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)] at hL
    rw [show 4*θ^2*(C*V)*Real.log N=4*θ*C*(θ*V*Real.log N) by ring,hProd]
    have H := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hNp.le (-d))
    rw [show (N:ℝ)^(-d)*(gap/(16*(C+1))*(N:ℝ)^d)=
      gap/(16*(C+1))*((N:ℝ)^(-d)*(N:ℝ)^d) by ring,← Real.rpow_add hNp,neg_add_cancel,
      Real.rpow_zero,mul_one] at H
    have HC := mul_le_mul_of_nonneg_left H (show 0≤4*θ*C by positivity)
    refine HC.trans ?_
    have hRatio : C/(C+1)≤1 := (div_le_one₀ (show 0<C+1 by positivity)).mpr (by linarith)
    have H' := mul_le_mul_of_nonneg_left hRatio (show 0≤θ*gap/4 by positivity)
    convert H' using 1
    · field_simp
      ring
    · ring
  refine ⟨hSmall,?_⟩
  have hEx : -θ*(gap-J)+(∑ i∈Finset.range n,q i)≤ -θ*gap/2 := by
    have hh := mul_le_mul_of_nonneg_left hEntrance hθ.le
    linarith only [hSum,hh]
  have hHalf : (N:ℝ)^(b/2)≤θ*gap := by
    have hr := (div_le_iff₀ hGap).mp hR
    have hh := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hNp.le (b/2))
    rw [show (N:ℝ)^(b/2)*((N:ℝ)^(b/2)*gap)=
      ((N:ℝ)^(b/2)*(N:ℝ)^(b/2))*gap by ring,← Real.rpow_add hNp] at hh
    rw [show b/2+b/2=b by ring] at hh
    simpa using hh
  have hTail := (Real.exp_le_exp.mpr (show -θ*gap/2≤ -(N:ℝ)^(b/2)/2 by linarith only [hHalf]))
  have hP' : Real.exp (-(N:ℝ)^(b/2)/2)≤(N:ℝ)^(-(k+2)) := by
    rw [neg_zero,Real.rpow_zero,mul_one] at hP
    have h0 := Real.exp_nonneg (-(N:ℝ)^(b/2)/2)
    linarith only [hP,h0]
  have hn' : (n:ℝ)≤(N:ℝ)^2 := by exact_mod_cast hn
  refine (mul_le_mul hn' ((Real.exp_le_exp.mpr hEx).trans (hTail.trans hP'))
    (Real.exp_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_add hNp]
  congr 1
  norm_num

set_option maxHeartbeats 1700000 in
theorem eventually_bflNoise_actual_critical_strip 
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hRootS : ∀ e∈s.edges,1<e.2) (hRootT : ∀ e∈t.edges,1<e.2)

    (M : ℕ) (γ ε lo up bPow k : ℝ) (hε : 0≤ε) (hγ : 0≤γ)
    (hGap : lo<up) (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (a b : Fin N) (m₀ δ : ℝ) (T : Finset Offer)
      (stop : TrackingState→Prop) (x : TrackingState) (n : ℕ),
    0≤δ → δ≤1/2 → n≤N^2 → 0<m₀-3*(n:ℝ) → (N:ℝ)≤m₀-3*(n:ℝ) →
    6*((s.edges.card+1:ℕ):ℝ)≤m₀-3*(n:ℝ) →
    6*((t.edges.card+1:ℕ):ℝ)≤m₀-3*(n:ℝ) →
    Real.log m₀-Real.log (m₀-3*(n:ℝ))≤Real.log N →
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤bflNoiseDensity m₀ n →
    bflNoiseScore s t hs ht a b M γ m₀ x<lo →
    (∀ z : TrackingState,¬stop z → z.index<n →
      BFLNoisePhysicalGuard s t hs ht a b m₀ δ ε T z) →
    (∀ z : TrackingState,¬stop z → z.index<n →
      lo≤bflNoiseScore s t hs ht a b M γ m₀ z → bflNoiseScore s t hs ht a b M γ m₀ z<up →
      (ordinaryChoices T z.graph ∅).Nonempty →
      (∑ u∈ordinaryChoices T z.graph ∅,(bflNoiseScore s t hs ht a b M γ m₀ (trackingNext T ∅ z u)-
        bflNoiseScore s t hs ht a b M γ m₀ z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0) →

    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ up≤bflNoiseScore s t hs ht a b M γ m₀ z) n x ≤ (N:ℝ)^(-k) := by
  let C := bflNoisePairConstant s t
  have hC : 0≤C := by unfold C bflNoisePairConstant; positivity
  filter_upwards [eventually_bflNoise_strip_numeric M C (up-lo) k ε γ bPow hC
    (sub_pos.mpr hGap) hk hγ hbPow hSlack] with N hNum
  intro a b m₀ δ T stop x n hδ hδ1 hn hm hNmass hmS hmT hlog hCut hInit hGuard hDrift
  let θ := (N:ℝ)^bPow
  let J := C*(N:ℝ)^(ε+γ-2/(M:ℝ))
  obtain ⟨hSmall,hTail⟩ := hNum m₀ n hn hm hlog
  have hθ : 0≤θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (bflNoise_actual_critical_strip s t hs ht hRootS hRootT a b M γ ε m₀ δ θ lo up J T
    stop x n hε hδ hδ1 hθ hGap.le hm hNmass hmS hmT hCut hSmall le_rfl hInit hGuard hDrift).trans hTail

end JSP960.BookPrivateCavity

