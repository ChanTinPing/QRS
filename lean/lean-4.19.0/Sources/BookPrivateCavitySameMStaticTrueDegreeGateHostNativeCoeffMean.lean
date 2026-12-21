module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalSum
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateNativeSectorAbs (N d l r k : ℕ) (G : Graph) (s a : ℝ) : ℝ :=
  ∑ z∈degreeGateNativeMarkedSector N d l r k G, |degreeGateNativeMarkedCoefficient N d G s a z|

theorem degree_gate_native_sector_abs_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ lowerCommonSteps N, ∀ l r k : ℕ, k≤l →
      let u := l+(r-k)
      (2+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
      let p := degreeAuxMass N i/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      ∀ d q : ℕ, q+l+1≤d → q+r+1≤d →
      ∀ (s h H : ℝ), s∈Set.Icc 0 1 → 0<h → 0≤H →
      ∀ (b : ℝ≥0∞) [Fact (b≤1)],
      (∀ G,t4ActualGood N a i G → DegreeGatePhysicalRowCal N q G b h H) →
      ∀ _base : Offer,
      let B := 2*(H^(1+2*u)*degreeGateModelQ h s*degreeGateForkMass h (l-k) (r-k) k 1)
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => degreeGateNativeSectorAbs N d l r k G s b.toReal)
        i 0 (physicalCompleteGraph N) ≤
        B * (2^(u+1) * (((u:ℝ)+2)^2 + ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^3) *
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u)) := by
  filter_upwards [degree_gate_combined_sector_guarded_mean hc hca hcw hcm K] with N hM
  intro i hi l r k hk u hu L hL p hp d q hl hr s h H hs hh hH b hb hCal base B
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let G₀ := physicalCompleteGraph N
  let F := fun G => degreeGateNativeSectorAbs N d l r k G s b.toReal
  let J := fun G => (degreeGateMarkedSectorImage N A G l r k).card
  have hB : 0≤B := by
    dsimp [B]
    apply mul_nonneg (by norm_num)
    apply mul_nonneg
    · unfold degreeGateModelQ
      positivity
    · rw [degree_gate_shared_trunk_fork_mass h hh,degree_gate_chain_mass_closed h hh]
      · have hP : 0≤degreeGatePriorityPrimitive h 1 := by
          unfold degreeGatePriorityPrimitive
          exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
        positivity
      · norm_num
      · norm_num
  have hMono (G : Graph) (hG : good (0+i) G) : F G ≤ B * J G := by
    let X := degreeGateNativeMarkedSector N d l r k G
    have hLocal (z : DegreeGateHostMarkedObject) (hz : z∈X) :
        |degreeGateNativeMarkedCoefficient N d G s b.toReal z|≤B :=
      degree_gate_native_sector_coefficient_bound N d q l r k G s h H b hs hh hH hl hr
        (hCal G (by simpa using hG)) z hz
    change (∑ z∈X,_) ≤ _
    calc
      _ ≤ ∑ _z∈X,B := sum_le_sum hLocal
      _ = B*X.card := by simp [mul_comm]
      _ ≤ _ := by
        have hJ : (X.card:ℝ)≤J G := by
          exact_mod_cast (Finset.card_le_card (degree_gate_native_marked_sector_subset N d l r k G base))
        exact mul_le_mul_of_nonneg_left hJ hB
  refine (degree_gate_guarded_mean_mono_terminal A good F (fun G=>B*J G) i 0 G₀ hMono).trans ?_
  rw [guardedHostMean_mul]
  exact mul_le_mul_of_nonneg_left (hM i hi l r k hk hu L hL hp) hB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
