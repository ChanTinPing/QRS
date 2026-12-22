module

public import BookPrivateCavitySameMStaticPositiveT4EdgeConcentration
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw Reservoir
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_native_degree_cap_slack (m : ℕ) (hm : 20000≤m) :
    (101/100:ℝ)*((m+2:ℕ):ℝ)*t4Nominal (m+2)≤(143/200:ℝ)*Real.sqrt (m:ℝ) := by
  let d := ((m+2:ℕ):ℝ)*t4Nominal (m+2)
  have hm' : (20000:ℝ)≤m := by exact_mod_cast hm
  have hd0 : 0≤d := by unfold d t4Nominal; positivity
  have hd2 : d^2=((m:ℝ)+2)/2 := by
    have hp : 0<Real.sqrt (2*(↑(m+2:ℕ):ℝ)) := by positivity
    unfold d t4Nominal
    rw [←div_eq_mul_inv,div_pow,Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  rw [mul_assoc]
  change (101/100:ℝ)*d≤(143/200:ℝ)*Real.sqrt (m:ℝ)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [show ((101/100:ℝ)*d)^2=(101/100:ℝ)^2*d^2 by rw [mul_pow],hd2,
    show ((143/200:ℝ)*Real.sqrt (m:ℝ))^2=(143/200:ℝ)^2*(m:ℝ) by rw [mul_pow,Real.sq_sqrt (by positivity)]]
  nlinarith only [hm']

def t4NativeDegreeUpperBad (n : ℕ) (a : ActualRank (physicalCompleteOffers n)) : Bool :=
  decide (∃ x : Fin n,(101/100:ℝ)*(n:ℝ)*t4Nominal n <
    (degree (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) a) x.val:ℝ))

theorem t4_carrier_max_degree_requires_native {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 20000≤Fintype.card V) (a : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    t4ActualMaxDegreeBad (physicalStaticRankCarrier V a)=true →
      t4NativeDegreeUpperBad (Fintype.card V+2) a=true := by
  classical
  let n := Fintype.card V+2
  let G := physicalStaticRankCarrier V a
  let H := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) a
  let e := staticCarrierRelabel V
  intro h
  obtain ⟨x,hx⟩ : ∃ x,(143/200:ℝ)*Real.sqrt (Fintype.card V:ℝ)<(graphVertexDeg G.1 x:ℝ) :=
    of_decide_eq_true h
  have hE : graphVertexDeg G.1 x=degree H (e x).val :=
    finiteTerminalGraphBool_degree e H (physicalRankTerminal_nodup n a)
      (fun _=>physicalRankTerminal_labels n a) x
  rw [hE] at hx
  exact decide_eq_true ⟨e x,(t4_native_degree_cap_slack _ hV).trans_lt hx⟩

theorem actual_static_max_degree_gate_of_native {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hNative : Tendsto (fun n=>weightedTest (fullWeight (t4RankN n)) (t4NativeDegreeUpperBad n)) atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (t4ActualMaxDegreeBad (V:=W i)))
      atTop (𝓝 0) := by
  classical
  let n (i : ℕ) := Fintype.card (W i)+2
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop.mpr (fun b=>(tendsto_atTop.mp hInf b).mono (fun _ h=>by dsimp [n]; omega))
  have hUp := hNative.comp hn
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
    have hCase := t4_carrier_max_degree_requires_native hi a
    change (if t4ActualMaxDegreeBad (physicalStaticRankCarrier (W i) a) then w else 0) ≤
      if t4NativeDegreeUpperBad (n i) a then w else 0
    by_cases h : t4ActualMaxDegreeBad (physicalStaticRankCarrier (W i) a)=true
    · rw [ite_eq_left h,ite_eq_left (hCase h)]
    · rw [ite_eq_right h]
      split
      · exact hw
      · exact le_rfl

theorem actual_static_global_gate_of_native_degree {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hNative : Tendsto (fun n=>weightedTest (fullWeight (t4RankN n)) (t4NativeDegreeUpperBad n)) atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (fun G=> !staticGlobalMainGateB G))
      atTop (𝓝 0) :=
  actual_static_global_gate_of_max_degree hInf (actual_static_max_degree_gate_of_native hInf hNative)
end
end JSP960.BookPrivateCavity.SameM
