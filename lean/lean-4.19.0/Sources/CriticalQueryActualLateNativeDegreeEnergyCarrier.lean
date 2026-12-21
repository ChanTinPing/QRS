module

public import CriticalQueryActualLateNativeAnnealedAdjacency
public import BookPrivateCavitySameMStaticTrueDegreeNativeCarrier
public import CriticalQueryTrueHostRWEndpoint
@[expose] public section

/-! The critical query energy and the independent cavity/structure
seat's Boolean-carrier energy are literally the same sum, not merely
comparable quantities. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Classical
noncomputable section

theorem native_boolean_graph_degree
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V≃W) (G : SimpleGraph W) [DecidableRel G.Adj] (B : V→V→Bool)
    (hB : ∀ x y,B x y=true↔G.Adj (e x) (e y)) (x : V) :
    observedDegree B x=degreeReal G (e x) := by
  unfold observedDegree degreeReal neighbors hostHits
  rw [card_filter]
  push_cast
  have h := Fintype.sum_equiv e (fun y=>if B x y then (1:ℝ) else 0)
    (fun y=>if G.Adj (e x) y then (1:ℝ) else 0) (by
      intro y
      by_cases hy : B x y=true
      · simp [hy,(hB x y).mp hy]
      · have hn : ¬G.Adj (e x) (e y) := fun hh=>hy ((hB x y).mpr hh)
        simp [hy,hn])
  exact h

theorem native_observed_degree_mean_eq {W : Type*} [Fintype W] [DecidableEq W]
    (B : W→W→Bool) (hW : 2≤Fintype.card W) :
    ((Fintype.card W:ℝ)-1)*observedDensity B=(∑ x,observedDegree B x)/(Fintype.card W:ℝ) := by
  have hh : (2:ℝ)≤Fintype.card W := by exact_mod_cast hW
  unfold observedDensity
  field_simp [show (Fintype.card W:ℝ)≠0 by linarith, show (Fintype.card W:ℝ)-1≠0 by linarith]
  ring

theorem native_host_mean_is_mean_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    FixedRawHostWindow.mean G=(∑ x,degreeReal G x)/(Fintype.card V:ℝ) := by
  unfold FixedRawHostWindow.mean forestActualMeanDegree forestUniformMean
  simp only [card_univ,degreeReal_eq_forest_univ_degree]

set_option maxHeartbeats 1950000 in
theorem native_terminal_degree_energy_is_carrier
    (V : Type*) [Fintype V] [DecidableEq V]
    (z : OriginalRank (Fintype.card V+2)) :
    nativeActualTerminalEnergy (Fintype.card V+2) z=degreeEnergy (physicalStaticRankCarrier V z).1 := by
  let n := Fintype.card V+2
  let G := terminalSampleHost n z
  let a := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) z
  let e := staticCarrierRelabel V
  let B := (physicalStaticRankCarrier V z).1
  have hse : G=removalSimpleGraph n a := degree_energy_terminal_host_eq n z
  have hB (x y : V⊕Bool) : B x y=true↔G.Adj (e x) (e y) := by
    rw [hse]
    change decide (edge (e x).val (e y).val∈a)=true↔
      (e x≠e y ∧ canonicalEdge (e x).val (e y).val∈a)
    rw [decide_eq_true_eq]
    constructor
    · intro hh
      refine ⟨fun hxy=>?_,hh⟩
      have h := (physicalRankTerminal_labels n z hh).1
      unfold edge at h
      rw [hxy,min_self,max_self] at h
      exact (lt_irrefl _) h
    · exact And.right
  have hd x : observedDegree B x=degreeReal G (e x) := native_boolean_graph_degree e G B hB x
  have hN : Fintype.card (V⊕Bool)=n := by simp [n,Fintype.card_sum]
  have h₁ : ((Fintype.card (V⊕Bool):ℝ)-1)*observedDensity B=FixedRawHostWindow.mean G := by
    rw [native_observed_degree_mean_eq B (by omega),native_host_mean_is_mean_degree,hN,Fintype.card_fin]
    have hh := Fintype.sum_equiv e (observedDegree B) (degreeReal G) hd
    exact congrArg (fun s=>s/(n:ℝ)) hh
  change (euclid (fun x=>degreeReal G x-FixedRawHostWindow.mean G))^2=degreeEnergy B
  unfold euclid degreeEnergy degreeDelta
  rw [Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _)),h₁]
  exact (Fintype.sum_equiv e _ _ (fun x=>by rw [hd x])).symm

theorem native_tuned_energy_gate_is_carrier
    (V : Type*) [Fintype V] [DecidableEq V] (a : ℝ)
    (z : OriginalRank (Fintype.card V+2)) :
    nativeTunedEnergyBad a (Fintype.card V+2) z=
      degreeEnergyCarrierBad V (nativeCriticalEnergyTolerance a/8) z := by
  let n := Fintype.card V+2
  let R := √(n:ℝ)
  let η := nativeCriticalEnergyTolerance a
  have hn : (0:ℝ)<n := by unfold n; positivity
  have hR : 0<R := Real.sqrt_pos.mpr hn
  have hS : R^(3+η/4)=R^3*(n:ℝ)^(η/8) := by
    have h3 : R^(3:ℝ)=R^3 := by
      convert Real.rpow_natCast R 3 using 1
    rw [Real.rpow_add hR,h3]
    congr 1
    unfold R
    rw [native_sqrt_power_to_population]
    congr 1
    ring
  apply Bool.eq_iff_iff.mpr
  unfold nativeTunedEnergyBad degreeEnergyCarrierBad
  rw [t4ClassicalBit_iff,decide_eq_true_eq,native_terminal_degree_energy_is_carrier]
  change R^(3+η/4)<_ ↔ R^3*(n:ℝ)^(η/8)<_
  rw [hS]

#print axioms native_terminal_degree_energy_is_carrier
#print axioms native_tuned_energy_gate_is_carrier
end
end JSP960.CriticalQuery.FixedSample
