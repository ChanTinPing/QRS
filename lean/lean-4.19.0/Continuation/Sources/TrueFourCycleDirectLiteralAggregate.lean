module

public import TrueFourCycleDirectLiteralZero
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly Filter
open scoped BigOperators Topology
noncomputable section

private theorem direct_stopped_seed_scale (n : ℕ) (V : Finset ℕ) (S : Finset Edge)
    (a : ℝ) (f : PrefixTrace (lowerCommonSteps n)→ℝ) :
    directNativeStoppedSeedMean n V S (fun h=>a*f h)=a*directNativeStoppedSeedMean n V S f := by
  classical
  unfold directNativeStoppedSeedMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  split_ifs <;> ring

private theorem direct_stopped_seed_sum {I : Type*} [Fintype I]
    (n : ℕ) (V : Finset ℕ) (S : Finset Edge)
    (f : I→PrefixTrace (lowerCommonSteps n)→ℝ) :
    directNativeStoppedSeedMean n V S (fun h=>∑ i,f i h)=
      ∑ i,directNativeStoppedSeedMean n V S (f i) := by
  classical
  unfold directNativeStoppedSeedMean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [←Finset.mul_sum]
  split_ifs <;> simp

private theorem direct_stopped_seed_zero (n : ℕ) (V : Finset ℕ) (S : Finset Edge) :
    directNativeStoppedSeedMean n V S (fun _=>0)=0 := by
  classical
  unfold directNativeStoppedSeedMean
  simp

def directLiteralRateTerm (n : ℕ) (c C : ℝ) (l : Fin 5) : ℝ :=
  (192*C^(l.val-1)*c^(4-l.val))*(n:ℝ)^(3/2-1/10000000000:ℝ)*Real.log (3*(n:ℝ))+
    (4*directDirtySeriesConst c l.val)*(n:ℝ)^(21/20:ℝ)+
    (12*81*1521*3^(l.val+2)*c^(4-l.val))*(n:ℝ)^(71/50:ℝ)+76*(n:ℝ)^(-12:ℝ)

def directGlobalRate (n : ℕ) (c C : ℝ) : ℝ :=
  ∑ l : Fin 5, directLiteralRateTerm n c C l

private theorem direct_literal_rate_term_nonnegative (n : ℕ) (hN : (1:ℝ)≤n) (c C : ℝ)
    (hc : 0≤c) (hC : 0≤C) (l : Fin 5) : 0≤directLiteralRateTerm n c C l := by
  have hlog : 0≤Real.log (3*(n:ℝ)) := Real.log_nonneg (by linarith only [hN])
  unfold directLiteralRateTerm directDirtySeriesConst
  positivity

theorem direct_global_rate_nonnegative (n : ℕ) (hn : 1≤n) (c C : ℝ)
    (hc : 0≤c) (hC : 0≤C) : 0≤directGlobalRate n c C :=
  Finset.sum_nonneg (fun l _ => direct_literal_rate_term_nonnegative n (by exact_mod_cast hn) c C hc hC l)

private theorem direct_literal_add_price_bounds (B C D U R x y z : ℝ)
    (hB : 0≤B) (hB1 : B≤1) (hD : 0≤D) (hU : 0≤U) (hR : 0≤R)
    (hx : x≤2*(C+D+R+4*U)) (hy : y≤2*U) (hz : z≤D+R) :
    B*(x+y)+(2*z+y)≤2*B*C+4*D+12*U+4*R := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hx hy) hB
  have hDrop := mul_le_mul_of_nonneg_right hB1 (show 0≤2*D+2*R+10*U by positivity)
  nlinarith only [h,hDrop,hy,hz]

set_option exponentiation.threshold 1520 in
set_option maxHeartbeats 750000 in
/-- All three physical prices enter one exact stopped seed box, and
the resulting total is already multiplied by n^4. The 4 is only the
number of rim slots; no event-conditioning multiplier is present. -/
theorem eventually_direct_literal_cell_aggregate (p b : ℕ→ℝ) (c C : ℝ)
    (hc : 0≤c) (hC : 0≤C)
    (hpb : ∀ᶠ n : ℕ in atTop, 0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2) ∧
      0≤b n ∧ b n≤1 ∧ b n≤C*benchmark (lowerCommonD n) 1) :
    ∀ᶠ n : ℕ in atTop,∀ (v : DirectFourLabels n) (S : Finset Edge),
      S∈directStaticSeedCells v →
      (n:ℝ)^4*directNativeStoppedSeedMean n (directNamedRoots v) S
        (fun h=>directActualFiniteCharge n v h (p n) (b n))≤4*directGlobalRate n c C := by
  classical
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl⟩
  filter_upwards [eventually_direct_literal_rim_means,
    eventual_nonincident_native_scales δ native_c4_cut_a_pos hδ,
    native_terminal_integer_bounds,hpb,eventually_ge_atTop (12:ℕ)]
    with n hPrice hSc hNum hp0 hn
  intro v S hS
  let q := directNativeQ n
  let D := lowerCommonD n
  let η := directNativeEta n
  let k := nativeTerminalDepth n
  let N := (n:ℝ)
  let V := directNamedRoots v
  let live := directSeedLive v S
  let L := liveRimCount live
  let G := physicalCompleteGraph n
  let box (f : PrefixTrace (lowerCommonSteps n)→ℝ) := directNativeStoppedSeedMean n V S f
  have hN : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hNC : 0≤directGlobalRate n c C := direct_global_rate_nonnegative n (by omega) c C hc hC
  obtain ⟨hp,hp₁,hpc,hb,hb₁,hbc⟩ := hp0
  have hSSub : S⊆tetraNamedSeed V := Finset.mem_powerset.mp hS
  have hS6 : S.card≤6 := by
    have hw := twice_tetraNamedSeed_card V
    rw [show V.card=4 from direct_roots_card v] at hw
    exact (Finset.card_le_card hSSub).trans (by omega)
  by_cases hFace : directSeedHasFace v S
  · obtain ⟨hS3,hChord⟩ := direct_seed_has_chord v S hSSub hFace
    have hL4 : L≤4 := by
      unfold L liveRimCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    let f (j : Fin 4) (h : PrefixTrace (lowerCommonSteps n)) :=
      if live j then (p n)^(4-L)*
        ((b n)^(L-1)*(directPairPay n v j h+directBackgroundPay n v j h)+
          (2*directPositiveClip n v j h+directBackgroundPay n v j h))
      else 0
    have hCmp : box (fun h=>directActualFiniteCharge n v h (p n) (b n))≤box (fun h=>∑ j,f j h) := by
      apply direct_stopped_seed_mean_mono
      intro h _ hExact
      obtain ⟨hLive,hf⟩ := direct_exact_seed_events v S h hExact
      have hF := hf.mpr hFace
      unfold directActualFiniteCharge
      simp only [hLive,hF,ite_true,direct_seed_live_count]
      dsimp only [f,L,live]
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hz : directSeedLive v S j = true
      · simp [hz,mul_add,mul_assoc]
      · simp [hz]
    have hRim (j : Fin 4) : N^4*box (f j)≤directGlobalRate n c C := by
      by_cases hj : live j=true
      · have he : labelledOrdinaryRimEdge v.val j∈S := of_decide_eq_true hj
        have hL1 : 1≤L := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
        have h₀ := hPrice v j S hSSub hS3 hS6 he
        have hExpand : box (f j)= (p n)^(4-L)*
          ((b n)^(L-1)*(box (directPairPay n v j)+box (directBackgroundPay n v j))+
            (2*box (directPositiveClip n v j)+box (directBackgroundPay n v j))) := by
          simp only [f,hj,ite_true,box,direct_stopped_seed_scale,direct_stopped_seed_mean_add]
        have hB1 : (b n)^(L-1)≤1 := pow_le_one₀ hb hb₁
        let clean := q^S.card*((1+η)^3*benchmark D 1)*timeBudget D
        let dirty := directNativeDirt n S.card
        let nuisance := directNativeNuisance n S.card
        let raw := N^(-23:ℝ)
        have h₁ : box (directPairPay n v j)≤2*(clean+dirty+raw+4*nuisance) := by
          have hp := h₀.1
          change box (directPairPay n v j)≤2*(clean+(dirty+raw+4*nuisance)) at hp
          simpa only [add_assoc] using hp
        have h₂ : box (directBackgroundPay n v j)≤2*nuisance := h₀.2.1
        have h₃ : box (directPositiveClip n v j)≤dirty+raw := h₀.2.2
        have hQ : 0≤q := hSc.1
        have hDd : 0<D := lt_of_lt_of_le zero_lt_one hNum.1
        have ht : 0≤timeBudget D := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
        have hB : 0≤benchmark D 1 := (benchmark_pos hDd.le (by norm_num)).le
        have hDirt : 0≤dirty := by dsimp [dirty,directNativeDirt,directDirtySeries]; positivity
        have hNu : 0≤nuisance := by dsimp [nuisance,directNativeNuisance]; positivity
        have hRaw : 0≤raw := by dsimp [raw]; positivity
        have hTop : box (f j) ≤ (p n)^(4-L)*
            (2*(b n)^(L-1)*clean+4*dirty+12*nuisance+4*raw) := by
          rw [hExpand]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
          exact direct_literal_add_price_bounds _ clean dirty nuisance raw _ _ _
            (pow_nonneg hb (L-1)) hB1 hDirt hNu hRaw h₁ h₂ h₃
        have hη0 : 0≤η := by dsimp [η,directNativeEta]; positivity
        have hη1 : η≤3 := by
          dsimp [η,directNativeEta]
          have hh : N^(-nativeC4CutA/4)≤N^(0:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN (by linarith [native_c4_cut_a_pos])
          rw [Real.rpow_zero] at hh
          linarith
        obtain ⟨_,hq1,_,hpool,hq2,hk,hdc⟩ := hSc
        have hDlow := (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
          (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn).2.2.1
        have hDhigh : D≤N := by
          have hh : N^(1/8000:ℝ)≤N^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
          rw [Real.rpow_one] at hh
          exact (by linarith : D≤1+2*D).trans (hdc.trans hh)
        have hExp : (2/10000000000:ℝ) = 2*sharedCutEta := by norm_num [sharedCutEta]
        have hLow : N^(2/10000000000:ℝ)≤D := by
          rw [hExp]
          exact hDlow
        have hUp : D≤4*N^(2/10000000000:ℝ) := by
          rw [hExp]
          exact hNum.2.1
        have hQpow : q≤3*N^(-(1:ℝ)/2+1/10000000000) := by
          change q≤3*N^(-(1:ℝ)/2+sharedCutEta) at hq2
          exact hq2
        have hCell := direct_exact_cell_scale n L S.card k (by omega) hL1 hL4 hS6 hChord
          q (p n) D η (b n) c C hQ hq1 hp hp₁ hη0 hη1 hb hC hc hbc
          hLow hDhigh hUp hpool hQpow hpc hk hdc
        refine (mul_le_mul_of_nonneg_left hTop (by positivity)).trans ?_
        let i : Fin 5 := ⟨L,by omega⟩
        have hTerm : directLiteralRateTerm n c C i ≤ directGlobalRate n c C :=
          Finset.single_le_sum (f:=directLiteralRateTerm n c C)
            (fun l _ => direct_literal_rate_term_nonnegative n hN c C hc hC l) (Finset.mem_univ i)
        have hCleanEq : (b n)^(L-1)*clean =
            q^S.card*(b n)^(L-1)*((1+η)^3*benchmark D 1*timeBudget D) := by
          unfold clean
          ac_rfl
        rw [mul_assoc (2:ℝ) ((b n)^(L-1)) clean,hCleanEq]
        exact hCell.trans hTerm
      · have h0 : f j=(fun _=>0) := by funext h; simp [f,hj]
        change N^4*directNativeStoppedSeedMean n V S (f j)≤_
        rw [h0,direct_stopped_seed_zero,mul_zero]
        exact hNC
    apply (mul_le_mul_of_nonneg_left hCmp (show 0≤N^4 by positivity)).trans
    change N^4*directNativeStoppedSeedMean n V S (fun h=>∑ j,f j h)≤_
    rw [direct_stopped_seed_sum,Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j _=>hRim j)).trans_eq (by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat])
  · have hZ : box (fun h=>directActualFiniteCharge n v h (p n) (b n))≤0 := by
      rw [←direct_stopped_seed_zero n V S]
      apply direct_stopped_seed_mean_mono
      intro h _ hExact
      exact (direct_actual_charge_zero_without_face n v h _ _
        (fun hf=>hFace ((direct_exact_seed_events v S h hExact).2.mp hf))).le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hZ).trans (mul_nonneg (by norm_num) hNC)

end
end JSP960.TrueFourCycle
