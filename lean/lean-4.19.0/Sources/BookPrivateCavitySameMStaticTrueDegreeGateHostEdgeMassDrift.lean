module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_edge_mass_mean_le (N i : ℕ) (base : Offer) (G : Graph)
    (P B L : ℝ) (hP : 0≤P) (hL : 0<L)
    (hCanon : ∀ e∈G,canonicalEdge e.1 e.2=e)
    (hCard : ((G.toFinset.card:ℕ):ℝ)≤B)
    (hLive : L≤((liveProposals (physicalCompleteOffers N) G).card:ℝ))
    (hRaw : ∀ e∈G.toFinset,|degreeGatePhysicalRawDrift N G base e|≤P) :
    let A := liveProposals (physicalCompleteOffers N) G
    let μ := degreeGateMeanStep A (degreeGatePhysicalPredictorStep (degreeGateEdgeMassCentered N base) i G) ()
    let S := ∑ e∈G.toFinset,|degreeGatePhysicalRawDrift N G base e|
    |μ|≤B*P/L ∧ |μ|≤S/L := by
  intro A μ S
  have hA : 0<(A.card:ℝ) := hL.trans_le hLive
  have H : |μ|≤S/L := by
    dsimp only [μ]
    rw [degree_gate_edge_mass_mean N base G i hCanon,abs_div,abs_of_pos hA]
    apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hA.le).trans
    exact div_le_div_of_nonneg_left (sum_nonneg fun _ _=>abs_nonneg _) hL hLive
  refine ⟨H.trans ?_,H⟩
  apply div_le_div_of_nonneg_right _ hL.le
  calc
    S≤∑ _∈G.toFinset,P := sum_le_sum hRaw
    _≤B*P := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hCard hP

theorem degree_gate_edge_mass_drift_guarded (N i : ℕ) (base : Offer) (A : ℕ→Graph→Prop)
    (P B Q L : ℝ) (hP : 0≤P) (hB : 0≤B) (hL : 0<L)
    (hCanon : ∀ G,A i G→∀ e∈G,canonicalEdge e.1 e.2=e)
    (hCard : ∀ G,A i G→((G.toFinset.card:ℕ):ℝ)≤B)
    (hLive : ∀ G,A i G→L≤((liveProposals (physicalCompleteOffers N) G).card:ℝ))
    (hRaw : ∀ G,A i G→∀ e∈G.toFinset,|degreeGatePhysicalRawDrift N G base e|≤P)
    (hMean : guardedHostMean (physicalCompleteOffers N) A
      (fun G=>∑ e∈G.toFinset,|degreeGatePhysicalRawDrift N G base e|) i 0 (physicalCompleteGraph N)≤Q) :
    let T := physicalCompleteOffers N
    let G₀ := physicalCompleteGraph N
    let F := degreeGateEdgeMassCentered N base
    guardedHostMean T A (fun G=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T G) (degreeGatePhysicalPredictorStep F i G))) i 0 G₀≤B*P*Q/L^2 := by
  intro T G₀ F
  let S (G : Graph) := ∑ e∈G.toFinset,|degreeGatePhysicalRawDrift N G base e|
  let K := B*P/L^2
  have hK : 0≤K := by dsimp [K]; positivity
  refine (degree_gate_guarded_mean_mono_terminal T A _
    (fun G=>K*S G) i 0 G₀ (fun G hg=>?_)).trans ?_
  · have hg' : A i G := by simpa using hg
    have H := degree_gate_edge_mass_mean_le N i base G P B L hP hL
      (hCanon G hg') (hCard G hg') (hLive G hg') (hRaw G hg')
    rw [degree_gate_one_dimensional_energy,←sq_abs,pow_two]
    refine (mul_le_mul H.1 H.2 (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [S,K]
    ring
  · rw [guardedHostMean_mul]
    exact (mul_le_mul_of_nonneg_left hMean hK).trans_eq (by dsimp only [K]; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
