module

public import TrueFourCycleFreshShortRawWheelClosure
public import RemovalTerminalLawEarlyTrackingBFLMomentPhysical
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
noncomputable section

theorem off_fresh_short_physical_seed_valid {N : ℕ}
    (G : Graph) (W : Finset Edge) (hW : W⊆G.toFinset)
    (hG : ∀ e∈G.toFinset,e.1<e.2 ∧ e.2<N) :
    bflMomentSeedValid (Finset.range N) W := by
  intro e he
  obtain ⟨h₁,h₂⟩ := hG e (hW he)
  exact ⟨h₁,Finset.mem_range.mpr (h₁.trans h₂),Finset.mem_range.mpr h₂⟩

/-- One actual fixed cell. The selected finite seed may come from
any of the three short charts; the common guard is the actual
accepted-chain spread guard, not a law on a second frozen host. -/
theorem off_fresh_short_paid_accepted_seed
    {N n M k : ℕ} (T : Finset Offer) (g G : Graph) (good : ℕ→Graph→Prop)
    (m₀ δ K : ℝ) (hm : 0 < m₀-3*(n:ℝ)) (hδ : 0≤δ) (hK : 0<K)
    (hg : ∀ i H,good i H → H.Nodup ∧
      (H.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ H.toFinset.Nonempty ∧ (∀ e∈H,e.1<e.2) ∧
      (∀ e∈H,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T H e).card:ℝ) ∧
         ((trackingWedges T H e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2)))
    (hG : ∀ e∈G.toFinset,e.1<e.2 ∧ e.2<N)
    (W : Finset Edge) (hW : W⊆G.toFinset) (hCard : W.card=2*k) (hM : 2*k≤M) :
    let m := m₀-3*(n:ℝ)
    let p := m/m₀
    let ε := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(K*m^2)+3/m
    guardedSeedSurvival T W good n 0 g≤Real.exp ((M:ℝ)*ε)*p^(2*k) := by
  have hh := guarded_union_spread_uniform_size T (Finset.range N) good g m₀ δ K n M
    hm hδ hK hg W (hCard.trans_le hM) (off_fresh_short_physical_seed_valid G W hW hG)
  simpa only [hCard] using hh

end
end JSP960.TrueFourCycle
