module

public import BookPrivateCavitySameMStaticObservedSpectralTrace
public import BookPrivateCavitySameMStaticCoefficientLimit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter JSP960.CriticalQuery.FixedSample
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem staticGlobalDegreeCap_full {k : ℕ} (G : StaticParityGraphType V k)
    (hG : StaticGlobalMainGate G) (x : V⊕Bool) :
    (fullNeighbors G.1 x).card≤staticGlobalDegreeCap (Fintype.card V) := by
  have h := degreeReal_eq_graphVertexDeg G.1 x
  change ((fullNeighbors G.1 x).card:ℝ)=(graphVertexDeg G.1 x:ℝ) at h
  apply Nat.le_floor
  rw [h]
  exact (hG.deg x).trans (by linarith only [Real.sqrt_nonneg (Fintype.card V:ℝ)])

theorem logForestCut_chord_mask_small :
    ∀ᶠ n : ℝ in atTop, ((logForestCut n+3:ℕ):ℝ)*fixedMaskQ n+
      staticSharpMaskEnvelope n≤1/2 := by
  have hM := logForestCut_mask_growth 2 (by norm_num)
  have hE := staticSharpMaskEnvelope_superpoly 0
  simp only [Real.rpow_zero,one_mul] at hE
  have h := (hM.add hE)
  simp only [add_zero] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop (2:ℝ)] with n hn hTwo
  have hQ : 0≤fixedMaskQ n := Real.rpow_nonneg (by linarith) _
  have hCut : 1≤logForestCut n := Nat.pos_of_ne_zero fun he=>by
    have hh := Nat.le_ceil (1000*Real.log n)
    change 1000*Real.log n≤(logForestCut n:ℝ) at hh
    rw [he,Nat.cast_zero] at hh
    linarith [Real.log_pos (show 1<n by linarith)]
  refine (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hQ) _).trans hn
  push_cast
  have hc : (1:ℝ)≤(logForestCut n:ℝ) := by exact_mod_cast hCut
  linarith

theorem staticFar_numerical_scale (n : ℝ) (d : ℕ) (hn : 2≤n) (hd' : (d:ℝ)≤Real.sqrt n) (L : ℕ) :
    (n+2)^2*(4*(200*Real.exp 4)*n*pinActivityCap n)*((117/125:ℝ)^L/(1-117/125)) +
      ((n+2)^2*(2*staticChordTailBound n d L 2)) ≤
      (16*(200*Real.exp 4)*(13/10)*3)*(n^2*Real.sqrt n)*((117/125:ℝ)^L/(1-117/125)) := by
  let C := 200*Real.exp 4
  let g := (117/125:ℝ)^L/(1-117/125)
  let z := pinActivityCap n
  have hz : 0≤z := by unfold z pinActivityCap; positivity
  have hg : 0≤g := by dsimp [g]; positivity
  have hD : (d:ℝ)^2≤n := (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2).trans_eq (Real.sq_sqrt (by linarith))
  have hN : (n+2)^2≤(2*n)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hS : n*z=(13/10)*Real.sqrt n := by
    unfold z pinActivityCap
    field_simp [Real.sqrt_ne_zero'.mpr (by linarith : 0<n)]
    nlinarith only [Real.sq_sqrt (show 0≤n by linarith)]
  unfold staticChordTailBound
  change _ + ((n+2)^2*(2*(2*C*2*(d:ℝ)^2*z*g)))≤(16*C*(13/10)*3)*(n^2*Real.sqrt n)*g
  calc
    _ = (n+2)^2*(4*C*(n*z)+8*C*((d:ℝ)^2*z))*g := by ring
    _ ≤ (2*n)^2*(4*C*(n*z)+8*C*(n*z))*g := by
      gcongr
    _ = _ := by rw [hS]; ring

theorem physicalColorCenter_le_one_of_global {k : ℕ} (G : StaticParityGraphType V k)
    (hG : StaticGlobalMainGate G) (hN : 2≤Fintype.card V) :
    |physicalColorCenter G.1|≤1 := by
  classical
  let n := (Fintype.card V:ℝ)
  let N := (Fintype.card (V⊕Bool):ℝ)
  have hn : 2≤n := by change (2:ℝ)≤(Fintype.card V:ℝ); exact_mod_cast hN
  have hN' : N=n+2 := by simp [N,n,Fintype.card_sum]
  have hD (x : V⊕Bool) : observedDegree G.1 x≤Real.sqrt n := by
    have hh : observedDegree G.1 x=(graphVertexDeg G.1 x:ℝ) := by
      unfold observedDegree graphVertexDeg
      push_cast
      apply Finset.sum_congr rfl
      intro a _
      cases G.1 x a <;> simp
    rw [hh]
    exact (hG.deg x).trans (by linarith only [Real.sqrt_nonneg n])
  have hq : observedDensity G.1≤Real.sqrt n/(n+1) := by
    have hNP : 0<N := by linarith
    have hNP' : 0<n+1 := by linarith
    have hSum : (∑ x,observedDegree G.1 x)≤N*Real.sqrt n := by
      calc
        _ ≤ ∑ _x : V⊕Bool,Real.sqrt n := Finset.sum_le_sum fun x _=>hD x
        _ = _ := by simp [N,nsmul_eq_mul]
    calc
      _ ≤ (N*Real.sqrt n)/(N*(N-1)) := div_le_div_of_nonneg_right hSum (mul_nonneg hNP.le (by linarith) : 0≤N*(N-1))
      _ = _ := by rw [show N-1=n+1 by linarith]; field_simp; ring
  have hq0 : 0≤observedDensity G.1 := by
    unfold observedDensity
    change 0≤(∑ x,observedDegree G.1 x)/(N*(N-1))
    apply div_nonneg _ (mul_nonneg (by linarith) (by linarith))
    exact Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun y _=> by split <;> norm_num
  unfold physicalColorCenter
  change |(N-4)*observedDensity G.1^2|≤1
  rw [abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
  calc
    _ ≤ n*(Real.sqrt n/(n+1))^2 := by gcongr; linarith
    _ = n^2/(n+1)^2 := by rw [div_pow,Real.sq_sqrt (by linarith)]; ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by linarith) (by linarith) 2)


set_option maxHeartbeats 500000 in
theorem actualStatic_far_geometry_eventually
    {W : ℕ→Type*} [∀ n,Fintype (W n)] [∀ n,DecidableEq (W n)]
    (hInf : Tendsto (fun n=>(Fintype.card (W n):ℝ)) atTop atTop)
    (P : ∀ n,StaticParityGraphType (W n) ((Fintype.card (W n)+1)%2)→ℝ)
    (hP : ∀ n G,0≤P n G) (hMass : ∀ n,∑ G,P n G≤1)
    (kept : ∀ n,StaticParityGraphType (W n) ((Fintype.card (W n)+1)%2)→Bool)
    (hGeom : ∀ i G,kept i G=true→actualStaticGoodGeometry G=true)
    (Bsq : ℕ→ℝ) (γ : ℝ) (hγ : 0≤γ)
    (hB : ∀ i,0≤Bsq i)
    (hOp : ∀ i G,kept i G=true→
      forestSpectralOpOK Finset.univ (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1) (Bsq i))
    (hRate : ∀ᶠ i in atTop, Real.sqrt (Bsq i)/(staticGlobalDegreeCap (Fintype.card (W i)):ℝ)≤
      (Fintype.card (W i⊕Bool):ℝ)^(-γ))
    (L₀ : ℕ) (hL₀ : 1≤γ*(L₀:ℝ)) :
    ∀ᶠ i in atTop, ∀ L : ℕ,L₀≤L →
      staticCommonGatedMoment (P i) (kept i) (fun G=>
        ∑ u : W i⊕Bool,∑ v : W i⊕Bool,
         ∑ s∈withinTipPairs G.1 u v (physicalXorComp G.1 u v G.2.1 G.2.2.1) \ xorNearPairs G.1 u v L,
        |globalTipWeight G.1 u v (physicalColorCenter G.1) s|) ≤
      (16*(200*Real.exp 4)*(13/10)*3)*
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))*((117/125:ℝ)^(L+1)/(1-117/125)) := by
  classical
  have hCrop := actual_cropped_parity_all_exteriors_eventually hInf
  filter_upwards [hCrop,hInf.eventually_ge_atTop (20000:ℝ),hInf.eventually fixed_crop_small_eventual,
    hInf.eventually fixed_mask_small_eventual,hInf.eventually logForestCut_chord_mask_small,hRate] with
    i hCrop hN hSmall hSharp hMask hR
  intro L hL
  let n := (Fintype.card (W i):ℝ)
  have hn : 20000≤Fintype.card (W i) := by exact_mod_cast hN
  let d := staticGlobalDegreeCap n
  let r := ⌈(d:ℝ)^2/5⌉₊
  let K := logForestCut n+1
  let Γ := StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)
  have hsplit (G : Γ) (hG : kept i G=true) : StaticGlobalMainGate G ∧
      actualAnyRootLongPath K G=false := by
    have h := Bool.and_eq_true_iff.mp (hGeom i G hG)
    refine ⟨of_decide_eq_true h.1,?_⟩
    cases hK' : actualAnyRootLongPath K G
    · rfl
    · have hh : actualAnyRootLongPath (logForestCut (Fintype.card (W i))+1) G=true := hK'
      simp [hh] at h
  have hHost (G : Γ) (u v : W i⊕Bool) (hG : kept i G=true) (_ : u≠v) :
      StaticActualHostRegime d r (rootPairRelabel G u v) :=
    staticGlobalMainGate_actualHost G rfl hn hSmall (hsplit G hG).1 u v
  obtain ⟨hd,hdLo,hdHi⟩ := staticGlobalDegreeCap_bounds n hN
  have hZ : pinActivityCap n≤1/4 := by
    unfold pinActivityCap
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
    have hh := Real.sqrt_le_sqrt (show (100:ℝ)≤n by linarith)
    rw [←show (10:ℝ)^2=100 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)] at hh
    linarith only [hh]
  have hTr (G : Γ) (hG : kept i G=true) (j : ℕ) (hj : j∈Finset.Ico (L+1) K) :
      ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^(j+2)):ℕ):ℝ)≤2*(d:ℝ)^(j+2) :=
    actualStatic_trace_window_of_operator_rate G d hd (staticGlobalDegreeCap_full G (hsplit G hG).1)
      (Bsq i) γ (hB i) hγ (hOp i G hG) hR L₀ hL₀ (j+2) (by have := (Finset.mem_Ico.mp hj).1; omega)
  have hMask' : ((K:ℝ)+2)*fixedMaskQ n+staticSharpMaskEnvelope n≤1/2 := by
    simpa only [K,n,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,show (1:ℝ)+2=3 by norm_num] using hMask
  have hFar := actualCommon_far_weight (Nat.mod_lt _ (by decide)) d r L K (by omega : 0<K)
    2 (by norm_num) (P i) (hP i) (hMass i) (kept i) hHost hTr hCrop hd hZ hdLo hdHi (by omega) hSharp hMask'
    (fun G hG=>(hsplit G hG).2) (fun G=>G.2.1) (fun G=>G.2.2.1)
    (fun G=>physicalColorCenter G.1) (fun G hg=>physicalColorCenter_le_one_of_global G (hsplit G hg).1 (by omega))
  refine hFar.trans ?_
  rw [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
  exact staticFar_numerical_scale n d (by linarith) (hdHi.trans (by linarith only [Real.sqrt_nonneg n])) (L+1)

end JSP960.BookPrivateCavity.SameM
