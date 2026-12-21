module

public import RemovalTerminalLawEarlyTrackingBFLRoleUniformPrefix
public import TrueFourCyclePrefixSignedGradientPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def longInjectiveEta : ℝ := 1/(canonicalBFLM:ℝ)
def longInjectiveGradGain : ℝ := terminalUniformDegreeExponent/2
def longInjectiveSlack : ℝ := longInjectiveGradGain/4
def longInjectiveGamma : ℝ := longInjectiveEta-longInjectiveSlack

def longInjectiveDelta (n i : ℕ) : ℝ :=
  bflSignedWeight canonicalBFLM 1 0 * sharedBFLζ n canonicalBFLM longInjectiveGamma i

def longInjectivePower (n : ℕ) : ℝ :=
  bflSignedWeight canonicalBFLM 1 0 * (n:ℝ)^longInjectiveSlack

def longInjectiveStripe (n : ℕ) (z : TrackingState) : Prop :=
  sharedBFLStripe n canonicalBFLM longInjectiveGamma z

theorem longInjective_exponents :
    0<longInjectiveSlack ∧ longInjectiveSlack<longInjectiveGradGain ∧
    0<longInjectiveGamma ∧ longInjectiveGamma<longInjectiveEta := by
  norm_num [longInjectiveSlack,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]

theorem eventually_longInjective_true_stripe_tail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅ (fun z => sharedBFLH n≤z.index)
        (fun z => ¬longInjectiveStripe n z) (sharedBFLH n) (physicalCompleteTrackingState n) ≤
        (n:ℝ)^(-q) := by
  unfold longInjectiveStripe
  apply eventually_sharedBFL_unconditional_from_physical canonicalBFLM
    (γ' := longInjectiveGamma/2) (bPow := longInjectiveSlack/3) (q := q)
    (a := longInjectiveGamma/16) (η := longInjectiveGamma/16)
    (ηD := longInjectiveGamma/16) (ηS := longInjectiveGamma/16)
    (ε := longInjectiveSlack/3)
  all_goals first
    | exact hq
    | (apply eventually_bflRole_closed_physical_drift canonicalBFLM <;>
        norm_num [longInjectiveSlack,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,
          terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM])
    | norm_num [longInjectiveSlack,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,
        terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]

theorem longInjective_density_pos {n i : ℕ} (hn : 12≤n) (hi : i≤sharedBFLH n) :
    0<sharedBFLp n i :=
  (Real.rpow_pos_of_pos (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega)) _).trans_le
    (sharedBFL_density_ceil (M:=canonicalBFLM) hn hi (by norm_num [canonicalBFLM]))

theorem longInjective_delta_exact {n i : ℕ} (hn : 12≤n) (hi : i≤sharedBFLH n) :
    longInjectiveDelta n i = longInjectivePower n / (Real.sqrt (n:ℝ)*sharedBFLp n i) := by
  have hx : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp := longInjective_density_pos hn hi
  change 0 < bflNoiseDensity (n.choose 2 : ℝ) i at hp
  unfold longInjectiveDelta longInjectivePower sharedBFLζ bflNoiseZeta
  simp only [←Real.rpow_add hx, Real.sqrt_eq_rpow]
  rw [show -(longInjectiveGamma)+(-(1/2:ℝ)+1/(canonicalBFLM:ℝ)) =
     longInjectiveSlack-1/2 by unfold longInjectiveGamma longInjectiveEta; ring]
  rw [Real.rpow_sub hx]
  unfold sharedBFLp
  field_simp [hp.ne', (Real.rpow_pos_of_pos hx (1/2:ℝ)).ne']

theorem longInjective_actual_all_pair {n : ℕ} (hn : 12≤n) (z : TrackingState)
    (hi : z.index≤sharedBFLH n) (hz : physicalCompleteStateOK n z)
    (hS : longInjectiveStripe n z) (u v : Fin n) (huv : u≠v) :
    |((allPairWedges (physicalCompleteOffers n) z.graph
      (canonicalEdge u.val v.val)).card:ℝ)-sharedBFLD n z.index| ≤
      longInjectiveDelta n z.index * sharedBFLD n z.index := by
  obtain ⟨hζ,_⟩ := sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma)
    hn hi (by norm_num [canonicalBFLM])
  exact bflRole_actual_pairs_before_exit (by norm_num [canonicalBFLM])
    (sharedBFLp n) (sharedBFLζ n canonicalBFLM longInjectiveGamma) z u v huv
    (physicalCompleteOffers n) (fun _ => mem_physicalCompleteOffers)
    (fun e he => (hz.2.2 e he).1) (longInjective_density_pos hn hi) hζ hS

theorem longInjective_actual_live_row {n : ℕ} (hn : 12≤n) (z : TrackingState)
    (hi : z.index≤sharedBFLH n) (hz : physicalCompleteStateOK n z)
    (hS : longInjectiveStripe n z) :
    z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=(n.choose 2:ℝ)-3*(z.index:ℝ) ∧
      z.graph.toFinset.Nonempty ∧ (∀ e∈z.graph,e.1<e.2 ∧ e.2<n) ∧
      ∀ e∈z.graph,
        |((trackingWedges (physicalCompleteOffers n) z.graph e).card:ℝ)-sharedBFLD n z.index|≤
          longInjectiveDelta n z.index*sharedBFLD n z.index :=
  sharedBFL_state_live hn (by norm_num [canonicalBFLM]) (by norm_num [canonicalBFLM])
    ((sharedBFLBeforeStrips_iff n canonicalBFLM longInjectiveGamma z).mpr ⟨hi,hz,hS⟩)

end
end JSP960.TrueFourCycle
