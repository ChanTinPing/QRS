module

public import TerminalDegreeLateEnergyPortableSignedDrift
public import TerminalDegreeLateEnergyPortableStripeFamily
@[expose] public section
namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookPrivateCavity.SameM Filter

set_option maxHeartbeats 3500000 in
/-- The actual common guards at the exact integer cutoff imply the
signed drift for every tracked ladder, every pair of roots, and both
signs; the stopped probability law now needs no drift hypothesis. -/
theorem eventually_bflRole_portable_closed_physical_drift
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff)
    {γ a ηO ηD ηS ε : ℝ} (hγ : 0<γ) (ha : 0<a) (hηO : 0<ηO)
    (hηD : 0<ηD) (hηS : 0<ηS) (hk : γ<2/(M:ℝ)) (hk' : γ<3/2+1/(M:ℝ))
    (hRound : ηD<2/(M:ℝ)) :
    ∀ᶠ N : ℕ in atTop,portableBFLPhysicalDrift cutoff N M γ a ηO ηD ηS ε := by
  filter_upwards [eventually_bflRole_asym_knobs M hγ ha hηO hηD hηS hk hk' hRound,
    eventually_ge_atTop (32:ℕ)] with N hKnobs hN
  intro z hStop _ a₀ b₀ hab u c s t hs ht hr hc hW sign hSign
  dsimp only
  intro hLo hUp hNon
  have hBefore : portableBFLBeforeStrips cutoff N M γ z.index z.graph := by
    classical
    exact not_not.mp (fun H => hStop (Or.inl H))
  have hAux : ¬portableBFLAllAuxBad cutoff N M γ a ηO ηD ηS ε z := fun H => hStop (Or.inr H)
  exact bflRole_physical_drift_from_cutoff_guards_portable hM hN hc0 hc1 hMcut ha hKnobs z hBefore hAux
    a₀ b₀ hab u c s t hs ht hr hc hW sign hSign hLo hUp.le hNon

#print axioms eventually_bflRole_portable_closed_physical_drift
end JSP960.RemovalTerminalLaw
