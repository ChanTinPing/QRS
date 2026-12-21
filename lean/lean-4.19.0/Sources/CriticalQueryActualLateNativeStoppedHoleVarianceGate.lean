module

public import CriticalQueryActualLateNativeStoppedHoleVariance0795
public import CriticalQueryActualLateNativeJointGate
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival
open scoped Topology Classical
noncomputable section

def nativeRMSHostBad (n : ℕ) (ε : ℝ) (z : OriginalRank n) : Bool :=
  nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z || terminalHostSignedGramBad n (ε/192) z

theorem native_RMS_host_gate_tendsto (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n))
      (nativeRMSHostBad n ε)) atTop (𝓝 0) := by
  have h1 := native_fifo_joint_host_gate_tendsto (1/4000) (by norm_num)
  have h2 := terminal_host_signed_gram_bad_tendsto (show 0<ε/192 by positivity)
  have h12 := h1.add h2
  rw [zero_add] at h12
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun z hz=>mul_nonneg ((actualRankLaw _).weight_nonneg z hz) (by
        unfold bit
        split <;> norm_num)
  · exact Eventually.of_forall fun n=>finite_prob_or_bound (actualRankLaw (physicalCompleteOffers n))
      (nativeFIFOHostBad n (nativeFIFOCap n (1/4000))) (terminalHostSignedGramBad n (ε/192))

theorem native_tuned_stopped_hole_variance_0795_gate (t ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    nativeRMSHostBad n ε z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := forestActualMeanDegree H G
      ∃ v : ℝ, 0≤v ∧ v≤ε*R^(2*(a-1)) ∧
        (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-d)^2)≤(H.card:ℝ)*d^2*v := by
  have hPower := eventual_const_rpow_absorption (c:=2) (show (1/4000:ℝ)<1/2000 by norm_num)
  filter_upwards [native_tuned_stopped_hole_variance_0795 t ε hε,hPower,eventually_ge_atTop (1:ℕ)] with n hV hPower hn
  intro z
  dsimp only
  intro h
  have hPair : nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z=false ∧
      terminalHostSignedGramBad n (ε/192) z=false := Bool.or_eq_false_iff.mp h
  obtain ⟨hD,hS,hC⟩ := native_fifo_host_gate_extract z hPair.1
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hA : 1≤(n:ℝ)^(1/4000:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hB : (nativeFIFOCap n (1/4000):ℝ)<(n:ℝ)^(1/4000:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hCap : (nativeFIFOCap n (1/4000):ℝ)≤(n:ℝ)^(1/2000:ℝ) := by linarith only [hPower,hA,hB]
  exact hV z hD hS hPair.2 (fun x y=>(hC x y).trans hCap)

#print axioms native_RMS_host_gate_tendsto
#print axioms native_tuned_stopped_hole_variance_0795_gate
end
end JSP960.CriticalQuery.FixedSample
