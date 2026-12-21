module

public import BookPrivateCavitySameMStaticObservedFarEndpoint
public import BookPrivateCavitySameMStaticPositiveT4TraceWindow
public import BookPrivateCavitySameMStaticCoefficientLimit
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter JSP960.CriticalQuery.FixedSample
open scoped BigOperators Topology
set_option maxHeartbeats 500000 in
theorem actualStatic_far_geometry_eventually_from_sixth
    {W : ℕ→Type*} [∀ n,Fintype (W n)] [∀ n,DecidableEq (W n)]
    (hInf : Tendsto (fun n=>(Fintype.card (W n):ℝ)) atTop atTop)
    (P : ∀ n,StaticParityGraphType (W n) ((Fintype.card (W n)+1)%2)→ℝ)
    (hP : ∀ n G,0≤P n G) (hMass : ∀ n,∑ G,P n G≤1)
    (kept : ∀ n,StaticParityGraphType (W n) ((Fintype.card (W n)+1)%2)→Bool)
    (hGeom : ∀ i G,kept i G=true→actualStaticGoodGeometry G=true)
    (hSix : ∀ᶠ i in atTop,∀ G,kept i G=true→
      ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^6):ℕ):ℝ)≤
        2*(staticGlobalDegreeCap (Fintype.card (W i)):ℝ)^6) :
    ∀ᶠ i in atTop, ∀ L : ℕ,3≤L →
      staticCommonGatedMoment (P i) (kept i) (fun G=>
        ∑ u : W i⊕Bool,∑ v : W i⊕Bool,
         ∑ s∈withinTipPairs G.1 u v (physicalXorComp G.1 u v G.2.1 G.2.2.1) \ xorNearPairs G.1 u v L,
        |globalTipWeight G.1 u v (physicalColorCenter G.1) s|) ≤
      (16*(200*Real.exp 4)*(13/10)*3)*
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))*((117/125:ℝ)^(L+1)/(1-117/125)) := by
  classical
  have hCrop := actual_cropped_parity_all_exteriors_eventually hInf
  filter_upwards [hCrop,hInf.eventually_ge_atTop (20000:ℝ),hInf.eventually fixed_crop_small_eventual,
    hInf.eventually fixed_mask_small_eventual,hInf.eventually logForestCut_chord_mask_small,hSix] with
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
    actual_full_trace_from_sixth G.1 G.2.1 G.2.2.1 d (staticGlobalDegreeCap_full G (hsplit G hG).1)
      2 (hR G hG) (j+2) (by have := (Finset.mem_Ico.mp hj).1; omega)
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
