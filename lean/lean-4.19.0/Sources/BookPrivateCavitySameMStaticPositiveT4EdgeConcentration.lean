module

public import BookPrivateCavitySameMStaticPositiveT4FreeEndpoint
public import BookPrivateCavitySameMStaticObservedRankEdgeCount
public import BookPrivateCavitySameMStaticPositiveT4MomentRate
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_edge_relative_variance :
    ∀ᶠ n : ℕ in atTop,
      mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/t4MeanScale n-1)^2)≤
        3*max t4MomentC1 t4MomentC2*t4FixedRateT n := by
  filter_upwards [t4_moment_lower_rate,t4_moment_upper_rate,eventually_ge_atTop (2:ℕ)] with n h2 h4 hn
  let t := t4FixedRateT n
  let C := max t4MomentC1 t4MomentC2
  let D := t4RankN n
  let f := fun r => (t4CountEdges n r:ℝ)/t4MeanScale n
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR := t4_normalization_remainders n hn
  have hμ : 0<t4MeanScale n := hR.1.1
  have ht : 0≤t := hR.1.2.2.1
  have hA : 1-C*t≤mean D (fun o=>(f o)^2) :=
    le_trans (by linarith [mul_le_mul_of_nonneg_right (le_max_left t4MomentC1 t4MomentC2) ht]) h2
  have hB : mean D (fun o=>(f o)^4)≤1+C*t :=
    h4.trans (by linarith [mul_le_mul_of_nonneg_right (le_max_right t4MomentC1 t4MomentC2) ht])
  have hDiff : mean D (fun o=>(f o-1)^2)≤mean D (fun o=>((f o)^2-1)^2) := by
    unfold mean
    refine sum_le_sum fun o ho=>mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg o ho)
    have h0 : 0≤f o := by dsimp [f]; positivity
    calc
      _ = (f o-1)^2*1 := by ring
      _ ≤ (f o-1)^2*(f o+1)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  have hMom : mean D (fun o=>((f o)^2-1)^2)
      =mean D (fun o=>(f o)^4)-2*mean D (fun o=>(f o)^2)+1 := by
    unfold mean
    conv_rhs =>
      arg 2
      rw [←D.total]
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun o _=>by ring)
  change mean D (fun o=>(f o-1)^2)≤3*C*t
  refine hDiff.trans ?_
  rw [hMom]
  linarith only [hA,hB]

def t4EdgeRatioBad (n : ℕ) (a : ActualRank (physicalCompleteOffers n)) : Bool :=
  decide ((1/1000:ℝ)≤|(t4CountEdges n a:ℝ)/t4MeanScale n-1|)

theorem t4_edge_ratio_bad_zero :
    Tendsto (fun n=>weightedTest (fullWeight (t4RankN n)) (t4EdgeRatioBad n)) atTop (𝓝 0) := by
  classical
  have hT : Tendsto t4FixedRateT atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0<t4FixedRateA/4 by linarith [t4_rate_constants.1])).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    change Tendsto (fun n : ℕ => (n:ℝ)^(-t4FixedRateA/4)) atTop (𝓝 0)
    rw [neg_div]
    exact h
  have hUp : Tendsto (fun n=>(3000000*max t4MomentC1 t4MomentC2)*t4FixedRateT n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hT.const_mul (3000000*max t4MomentC1 t4MomentC2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall fun n=>by
      unfold weightedTest
      exact sum_nonneg (fun a _=>by split; exact fullWeight_nonneg _ _; exact le_rfl)
  · filter_upwards [t4_edge_relative_variance] with n hn
    rw [t4_weightedTest_fullWeight]
    have hP : prob (t4RankN n) (t4EdgeRatioBad n)≤1000000*
        mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/t4MeanScale n-1)^2) := by
      unfold prob mean
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      let t := (t4CountEdges n a:ℝ)/t4MeanScale n-1
      have hW := (t4RankN n).weight_nonneg a ha
      by_cases hh : (1/1000:ℝ)≤|t|
      · have hE : t4EdgeRatioBad n a=true := decide_eq_true hh
        have hD := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/1000) hh (2:ℕ)
        rw [sq_abs] at hD
        have hP := mul_le_mul_of_nonneg_left hD hW
        norm_num at hP
        have he : (t4RankN n).weight a = 1000000*((t4RankN n).weight a*(1/1000000:ℝ)) := by ring
        change (t4RankN n).weight a*bit (t4EdgeRatioBad n a)≤1000000*((t4RankN n).weight a*t^2)
        rw [hE,bit,ite_eq_left rfl,mul_one]
        exact he.trans_le (mul_le_mul_of_nonneg_left hP (by norm_num))
      · have hE : t4EdgeRatioBad n a=false := decide_eq_false hh
        rw [hE,bit,ite_eq_right (by decide : false≠true),mul_zero]
        positivity
    exact hP.trans ((mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤1000000)).trans_eq (by ring))
theorem t4_meanScale_sqrt_form (n : ℕ) (hn : 0<n) :
    t4MeanScale n=(t4FreeB/2)*((n:ℝ)-1)*Real.sqrt (n:ℝ) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn0
  have h2 : 0<Real.sqrt 2 := by positivity
  unfold t4MeanScale t4Nominal t4FreeB
  rw [Nat.cast_choose_two,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  field_simp [hs.ne',h2.ne']
  have he : Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ)=(n:ℝ) := by rw [←pow_two,Real.sq_sqrt hn0.le]
  calc
    _ = ((n:ℝ)-1)*(n:ℝ) := by ring
    _ = ((n:ℝ)-1)*(Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ)) := by rw [he]
    _ = _ := by ring

theorem t4_meanScale_static_window (m : ℕ) (hm : 20000≤m) :
    (353/1000:ℝ)*(m:ℝ)^(3/2:ℝ)≤t4MeanScale (m+2) ∧
      t4MeanScale (m+2)≤(355/1000:ℝ)*(m:ℝ)^(3/2:ℝ) := by
  let x := (m:ℝ)
  have hx : (20000:ℝ)≤x := by dsimp [x]; exact_mod_cast hm
  have hx0 : 0<x := by linarith
  have hB0 : 0≤t4FreeB := by unfold t4FreeB; positivity
  have hB1 : (706/1000:ℝ)≤t4FreeB :=
    (sq_le_sq₀ (by norm_num) hB0).mp (by rw [t4_freeB_square]; norm_num)
  have hB2 : t4FreeB≤(708/1000:ℝ) :=
    (sq_le_sq₀ hB0 (by norm_num)).mp (by rw [t4_freeB_square]; norm_num)
  have hsL : Real.sqrt x≤Real.sqrt (x+2) := Real.sqrt_le_sqrt (by linarith)
  have hsU : Real.sqrt (x+2)≤(1001/1000:ℝ)*Real.sqrt x := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hx0.le,Real.sq_sqrt (by positivity)]
    nlinarith only [hx]
  have hxU : x+1≤(1001/1000:ℝ)*x := by linarith only [hx]
  have he : x^(3/2:ℝ)=x*Real.sqrt x := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx0,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hForm : t4MeanScale (m+2)=(t4FreeB/2)*(x+1)*Real.sqrt (x+2) := by
    rw [t4_meanScale_sqrt_form (m+2) (by omega)]
    push_cast
    unfold x
    ring
  change (353/1000:ℝ)*x^(3/2:ℝ) ≤ _ ∧ _ ≤ (355/1000:ℝ)*x^(3/2:ℝ)
  rw [hForm,he]
  constructor
  · calc
      _ = ((353/1000:ℝ)*x)*Real.sqrt x := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hB1]) (by linarith only [hx])
        (by positivity) (by positivity)) hsL (by positivity) (by positivity)
  · have h11 : t4FreeB/2≤(354/1000:ℝ) := by linarith only [hB2]
    calc
      _ ≤ ((354/1000:ℝ)*((1001/1000:ℝ)*x))*((1001/1000:ℝ)*Real.sqrt x) :=
        mul_le_mul (mul_le_mul h11 hxU (by positivity) (by norm_num)) hsU (by positivity) (by positivity)
      _ ≤ _ := by
        have hC : (354/1000:ℝ)*(1001/1000)^2≤355/1000 := by norm_num
        have h := mul_le_mul_of_nonneg_right hC (show 0≤x*Real.sqrt x by positivity)
        nlinarith only [h]
def t4ActualEdgeWindowBad {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : StaticParityGraphType V k) : Bool :=
  decide (¬((351/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)≤(staticGraphEdgeCount G).val ∧
    ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)))

theorem t4_carrier_edge_bad_requires_ratio_bad {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 20000≤Fintype.card V) (a : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    t4ActualEdgeWindowBad (physicalStaticRankCarrier V a)=true →
      t4EdgeRatioBad (Fintype.card V+2) a=true := by
  classical
  let m := Fintype.card V
  let n := m+2
  let G := physicalStaticRankCarrier V a
  let μ := t4MeanScale n
  let x : ℝ := t4CountEdges n a
  let s : ℝ := (m:ℝ)^(3/2:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have hμ : 0<μ := (show 0<(n:ℝ)/4 by positivity).trans_le
    (t4MeanScale_lower n (by dsimp [n]; omega))
  have hS : 0≤s := Real.rpow_nonneg (by positivity) _
  have hM := t4_meanScale_static_window m hV
  change (353/1000:ℝ)*s≤μ ∧ μ≤(355/1000:ℝ)*s at hM
  intro hB
  by_contra hh
  have hR : |x/μ-1|<1/1000 := lt_of_not_ge (fun h=>hh (decide_eq_true h))
  have hL : (1-1/1000:ℝ)*μ≤x :=
    (le_div_iff₀ hμ).mp (by have := (abs_lt.mp hR).1; linarith)
  have hU : x≤(1+1/1000:ℝ)*μ :=
    (div_le_iff₀ hμ).mp (by have := (abs_lt.mp hR).2; linarith)
  have hL' : (351/1000:ℝ)*s≤x := by
    refine (le_trans ?_ (mul_le_mul_of_nonneg_left hM.1 (by norm_num : (0:ℝ)≤1-1/1000))).trans hL
    nlinarith only [hS]
  have hU' : x≤(359/1000:ℝ)*s := by
    refine hU.trans ((mul_le_mul_of_nonneg_left hM.2 (by norm_num : (0:ℝ)≤1+1/1000)).trans ?_)
    nlinarith only [hS]
  have hCount : ((staticGraphEdgeCount G).val:ℝ)=x :=
    congrArg (fun v : ℕ => (v:ℝ)) (rankCarrier_edgeCount_eq V a)
  have hBad : ¬((351/1000:ℝ)*s≤((staticGraphEdgeCount G).val:ℝ) ∧
      ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*s) := of_decide_eq_true hB
  rw [hCount] at hBad
  exact hBad ⟨hL',hU'⟩

theorem actual_static_edge_window_gate {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (t4ActualEdgeWindowBad (V:=W i)))
      atTop (𝓝 0) := by
  classical
  let n (i : ℕ) := Fintype.card (W i)+2
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop.mpr (fun b=>(tendsto_atTop.mp hInf b).mono (fun _ h=>by dsimp [n]; omega))
  have hUp := t4_edge_ratio_bad_zero.comp hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall fun i=>by
      unfold weightedTest
      exact sum_nonneg (fun G _=>by split; exact actualPhysicalStaticMass_nonneg _ G; exact le_rfl)
  · filter_upwards [hInf.eventually_ge_atTop (20000:ℕ)] with i hi
    unfold actualPhysicalStaticMass actualStaticRankPush
    rw [weightedTest_pushforward_finite]
    unfold weightedTest
    apply sum_le_sum
    intro a _
    let w := fullWeight (t4RankN (n i)) a
    have hw : 0≤w := fullWeight_nonneg _ _
    have hCase := t4_carrier_edge_bad_requires_ratio_bad hi a
    change (if t4ActualEdgeWindowBad (physicalStaticRankCarrier (W i) a) then w else 0) ≤
      if t4EdgeRatioBad (n i) a then w else 0
    by_cases h : t4ActualEdgeWindowBad (physicalStaticRankCarrier (W i) a)=true
    · rw [ite_eq_left h,ite_eq_left (hCase h)]
    · rw [ite_eq_right h]
      split
      · exact hw
      · exact le_rfl
def t4ActualMaxDegreeBad {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : StaticParityGraphType V k) : Bool :=
  decide (∃ x,(graphVertexDeg G.1 x:ℝ)>(143/200:ℝ)*Real.sqrt (Fintype.card V))

theorem actual_static_global_gate_of_max_degree {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hDegree : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (t4ActualMaxDegreeBad (V:=W i))) atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (fun G=> !staticGlobalMainGateB G))
      atTop (𝓝 0) := by
  classical
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  let B1 (i : ℕ) := weightedTest (P i) (t4ActualMaxDegreeBad (V:=W i))
  let B2 (i : ℕ) := weightedTest (P i) (t4ActualEdgeWindowBad (V:=W i))
  let B3 (i : ℕ) := weightedTest (P i) (t4ActualFreeBad (V:=W i))
  have hAll : Tendsto (fun i=>B1 i+B2 i+B3 i) atTop (𝓝 0) := by
    simpa only [add_zero] using (hDegree.add (actual_static_edge_window_gate hInf)).add (actual_static_free_gate hInf)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAll
  · exact Eventually.of_forall fun i=>by
      unfold weightedTest
      exact sum_nonneg (fun G _=>by split; exact actualPhysicalStaticMass_nonneg _ G; exact le_rfl)
  · exact Eventually.of_forall fun i=>by
      unfold B1 B2 B3 weightedTest
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_le_sum
      intro G _
      let w := P i G
      have hw : 0≤w := actualPhysicalStaticMass_nonneg _ G
      change (if !staticGlobalMainGateB G then w else 0)≤
        (if t4ActualMaxDegreeBad G then w else 0)+(if t4ActualEdgeWindowBad G then w else 0)+
          (if t4ActualFreeBad G then w else 0)
      have hBad : (!staticGlobalMainGateB G)=true →
          t4ActualMaxDegreeBad G=true ∨ t4ActualEdgeWindowBad G=true ∨ t4ActualFreeBad G=true := by
        intro h
        by_contra hh
        push Not at hh
        have hD : ∀ x,(graphVertexDeg G.1 x:ℝ)≤(143/200:ℝ)*Real.sqrt (Fintype.card (W i)) :=
          fun x=>le_of_not_gt (fun hx=>hh.1 (decide_eq_true ⟨x,hx⟩))
        have hLoHi :
            (351/1000:ℝ)*(Fintype.card (W i):ℝ)^(3/2:ℝ)≤(staticGraphEdgeCount G).val ∧
              ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*(Fintype.card (W i):ℝ)^(3/2:ℝ) :=
          Classical.not_not.mp (fun h=>hh.2.1 (decide_eq_true h))
        have hFree : (3003/10000:ℝ)*(Fintype.card (W i):ℝ)^2≤((freeFullSites G.1).card:ℝ) :=
          le_of_not_gt (fun hx=>hh.2.2 (decide_eq_true hx))
        have hOK : staticGlobalMainGateB G=true := decide_eq_true ⟨hD,hLoHi.1,hLoHi.2,hFree⟩
        simp [hOK] at h
      by_cases h : (!staticGlobalMainGateB G)=true
      · rw [ite_eq_left h]
        rcases hBad h with hf|hf|hf
        · rw [ite_eq_left hf]
          split <;> split <;> linarith
        · rw [ite_eq_left hf]
          split <;> split <;> linarith
        · rw [ite_eq_left hf]
          split <;> split <;> linarith
      · rw [ite_eq_right h]
        split <;> split <;> split <;> linarith
end
end JSP960.BookPrivateCavity.SameM
