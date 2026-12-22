module

public import BookPrivateCavitySameMStaticPositiveT4TrueSixHigh
public import BookPrivateCavitySameMStaticPositiveT4FarWindow
public import BookPrivateCavitySameMStaticObservedSpectralRelabel
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Matrix Topology
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

theorem t4_closed_six_relabel (M : V→V→ℝ) (N : W→W→ℝ) (e : V≃W)
    (h : ∀ x y,M x y=N (e x) (e y)) :
    forestClosedSixMass univ M=forestClosedSixMass univ N := by
  classical
  rw [forest_closed_six_explicit,forest_closed_six_explicit]
  simp only [h]
  rw [e.sum_comp (fun x : W => ∑ y : V, ∑ w : V, ∑ z : V, ∑ u : V, ∑ v : V, N x (e u) * N (e u) (e v) * N (e v) (e y) * N (e y) (e w) * N (e w) (e z) * N (e z) x)]
  refine sum_congr rfl fun x _=>?_
  rw [e.sum_comp (fun y : W => ∑ w : V, ∑ z : V, ∑ u : V, ∑ v : V, N x (e u) * N (e u) (e v) * N (e v) y * N y (e w) * N (e w) (e z) * N (e z) x)]
  refine sum_congr rfl fun y _=>?_
  rw [e.sum_comp (fun w : W => ∑ z : V, ∑ u : V, ∑ v : V, N x (e u) * N (e u) (e v) * N (e v) y * N y w * N w (e z) * N (e z) x)]
  refine sum_congr rfl fun w _=>?_
  rw [e.sum_comp (fun z : W => ∑ u : V, ∑ v : V, N x (e u) * N (e u) (e v) * N (e v) y * N y w * N w z * N z x)]
  refine sum_congr rfl fun z _=>?_
  rw [e.sum_comp (fun u : W => ∑ v : V, N x u * N u (e v) * N (e v) y * N y w * N w z * N z x)]
  refine sum_congr rfl fun u _=>?_
  rw [e.sum_comp (fun v : W =>  N x u * N u v * N v y * N y w * N w z * N z x)]

variable [DecidableEq V]

theorem t4_matrix_trace_eq_closed_six (A : Matrix V V ℝ) :
    Matrix.trace (A^6)=forestClosedSixMass Finset.univ A := by
  classical
  rw [show (6:ℕ)=3+3 by decide,pow_add]
  unfold Matrix.trace forestClosedSixMass
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  have h (a b : V) : (A^3) a b=forestKernelCube univ A a b := by
    rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one,pow_two]
    rfl
  simp only [h]

theorem t4_carrier_trace_eq_terminal (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    let n := Fintype.card V+2
    let G := physicalStaticRankCarrier V r
    ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^6):ℕ):ℝ) =
      forestClosedSixMass univ (forestAdjMatrix (terminalSampleHost n r)) := by
  classical
  let n := Fintype.card V+2
  let G := physicalStaticRankCarrier V r
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  let e := staticCarrierRelabel V
  let M := (Nat.castRingHom ℝ).mapMatrix (frozenAdjMatrix (fullNeighbors G.1))
  have hm : ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^6):ℕ):ℝ)=Matrix.trace (M^6) := by
    unfold M
    rw [←map_pow]
    simp [Matrix.trace,RingHom.mapMatrix_apply,Matrix.map_apply]
  dsimp only
  change ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^6):ℕ):ℝ)=_
  rw [hm,t4_matrix_trace_eq_closed_six]
  apply t4_closed_six_relabel _ _ e
  intro x y
  change M x y = forestAdjMatrix (terminalSampleHost n r) (e x) (e y)
  rw [show M x y=forestAdjMatrix (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1) x y from
    real_frozenAdjMatrix_entry G.1 G.2.1 G.2.2.1 x y,forest_terminal_adjacency_fin_nat]
  have hE : G.1 x y=true ↔ (forestNativeGraph g).Adj (e x).val (e y).val := by
    change (finiteTerminalGraphBool e g x y=true) ↔ _
    by_cases h : x=y
    · subst y
      have hdiag : finiteTerminalGraphBool e g x x=false := G.2.2.1 x
      simp [hdiag,forestNativeGraph]
    · have hne : (e x).val≠(e y).val := fun hh=>h (e.injective (Fin.ext hh))
      unfold finiteTerminalGraphBool forestNativeGraph
      simp [hne,edge]
      exact decide_eq_true_iff
  unfold forestAdjMatrix
  by_cases hb : G.1 x y=true
  · exact ite_eq_left (show (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1).Adj x y from hb) |>.trans
      (ite_eq_left (hE.mp hb)).symm
  · exact ite_eq_right (show ¬(staticBoolSimpleGraph G.1 G.2.1 G.2.2.1).Adj x y from hb) |>.trans
      (ite_eq_right (fun hh=>hb (hE.mpr hh))).symm
theorem t4_nominal_six_below_static_cap (m : ℕ) (hm : 20000≤m) :
    (7/5:ℝ)*(((m+2:ℕ):ℝ)*t4Nominal (m+2))^6≤2*(staticGlobalDegreeCap m:ℝ)^6 := by
  let x := (m:ℝ)
  let d := ((m+2:ℕ):ℝ)*t4Nominal (m+2)
  have hx : (20000:ℝ)≤x := by dsimp [x]; exact_mod_cast hm
  have hx0 : 0<x := by linarith
  have hs := Real.sq_sqrt hx0.le
  have hs50 : 50≤Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
  have hLo : (7/10:ℝ)*Real.sqrt x≤(staticGlobalDegreeCap x:ℝ) := by
    have hh := Nat.lt_floor_add_one ((18/25:ℝ)*Real.sqrt x)
    unfold staticGlobalDegreeCap
    linarith only [hs50,hh]
  have hd0 : 0≤d := by unfold d t4Nominal; positivity
  have hd2 : d^2=(x+2)/2 := by
    have hp : 0<Real.sqrt (2*(↑(m+2:ℕ):ℝ)) := by positivity
    unfold d t4Nominal
    rw [←div_eq_mul_inv,div_pow,Real.sq_sqrt (by positivity)]
    push_cast
    unfold x
    field_simp
  have hUp : d≤(73/100:ℝ)*Real.sqrt x := by
    apply (sq_le_sq₀ hd0 (by positivity)).mp
    rw [hd2,mul_pow,hs]
    nlinarith
  have hD : ((19/20:ℝ)*d)≤(staticGlobalDegreeCap x:ℝ) := by
    have hU := mul_le_mul_of_nonneg_left hUp (by norm_num : (0:ℝ)≤19/20)
    linarith only [hU,hLo,Real.sqrt_nonneg x]
  have hC := pow_le_pow_left₀ (by positivity : 0≤(19/20:ℝ)*d) hD (6:ℕ)
  rw [mul_pow] at hC
  change (7/5:ℝ)*d^6≤2*(staticGlobalDegreeCap x:ℝ)^6
  nlinarith only [hC,pow_nonneg hd0 6]
def t4ActualTraceSixBad {k : ℕ} (G : StaticParityGraphType V k) : Bool :=
  decide (2*(staticGlobalDegreeCap (Fintype.card V):ℝ)^6 <
    ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^6):ℕ):ℝ))

theorem actual_static_trace_six_gate {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (t4ActualTraceSixBad (V:=W i)))
      atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let n (i : ℕ) := Fintype.card (W i)+2
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop.mpr (fun b=>(tendsto_atTop.mp hInf b).mono (fun _ h=>by dsimp [n]; omega))
  have h := hn.eventually (t4_true_sixth_high_probability (ε/2) (by positivity))
  filter_upwards [h,hInf.eventually_ge_atTop (20000:ℕ)] with i h hi
  let k := Fintype.card (W i)
  let D := actualRankLaw (physicalCompleteOffers (n i))
  let d := ((n i):ℝ)*t4Nominal (n i)
  have hCap : (7/5:ℝ)*d^6≤2*(staticGlobalDegreeCap k:ℝ)^6 :=
    t4_nominal_six_below_static_cap k hi
  have hh : weightedTest (actualPhysicalStaticMass (W i)) (t4ActualTraceSixBad (V:=W i))≤ε/2 := by
    unfold actualPhysicalStaticMass actualStaticRankPush
    rw [weightedTest_pushforward_finite]
    have he : weightedTest (fullWeight D) (fun r=>t4ActualTraceSixBad (physicalStaticRankCarrier (W i) r)) =
        prob D (fun r=>t4ActualTraceSixBad (physicalStaticRankCarrier (W i) r)) := by
      rw [prob_eq_fullWeight]
      unfold weightedTest
      apply sum_congr rfl
      intro r _
      cases hb : t4ActualTraceSixBad (physicalStaticRankCarrier (W i) r) <;> simp [hb,bit]
    change weightedTest (fullWeight D) _ ≤ _
    rw [he]
    unfold prob
    refine (sum_le_sum (s:=D.outcomes) (fun r hr=>?_)).trans h
    let G := physicalStaticRankCarrier (W i) r
    change D.weight r*bit (t4ActualTraceSixBad G)≤
      if (7/5:ℝ)*d^6<forestClosedSixMass univ (forestAdjMatrix (terminalSampleHost (n i) r))
        then D.weight r else 0
    have hE := t4_carrier_trace_eq_terminal (V:=W i) r
    have hp : t4ActualTraceSixBad G=true ↔
        2*(staticGlobalDegreeCap k:ℝ)^6<
          forestClosedSixMass univ (forestAdjMatrix (terminalSampleHost (n i) r)) := by
      unfold t4ActualTraceSixBad
      rw [decide_eq_true_eq]
      exact hE ▸ Iff.rfl
    by_cases hp' : t4ActualTraceSixBad G=true
    · rw [hp',bit,ite_eq_left rfl,mul_one,ite_eq_left (hCap.trans_lt (hp.mp hp'))]
    · have hF : t4ActualTraceSixBad G=false := Bool.eq_false_iff.mpr hp'
      rw [hF,bit,ite_eq_right (by decide : false≠true),mul_zero]
      split
      · exact D.weight_nonneg r hr
      · exact le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg]
  · linarith
  · unfold weightedTest
    exact sum_nonneg (fun G _=>by split; exact actualPhysicalStaticMass_nonneg _ G; exact le_rfl)
end
end JSP960.BookPrivateCavity.SameM
