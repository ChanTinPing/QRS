module

public import TrueFourCycleIndependentOffFreshDeepNativeEndpointRelative
public import TrueFourCycleIndependentOffFreshDeepStripePointwise
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Matrix Topology
noncomputable section

theorem off_fresh_spoke_degree_le_complete_vertex_count (N : ℕ) (G : Graph)
    (u : GraphVertex G) (hsort : ∀ e∈G.toFinset,e.1<e.2)
    (hbounds : ∀ e∈G.toFinset,e.2<N) :
    Fintype.card (effectivePhysicalSpoke G u)≤N := by
  let E := offFreshSpokeNeighborEquiv G u hsort
  let f (e : effectivePhysicalSpoke G u) : Fin N :=
    ⟨offEndpoint u.1 e.1.1,by
      have h := hbounds e.1.1 e.1.2
      have h' := hsort e.1.1 e.1.2
      unfold offEndpoint
      split <;> omega⟩
  have hInj : Function.Injective f := by
    intro e₁ e₂ h
    apply E.injective
    apply Subtype.ext
    exact congrArg (fun i : Fin N=>i.val) h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hInj

/-- Choose the fixed flattening power before the path-length
cutoff. Despite its small spectral exponent the wheel bound
makes its relative endpoint contribution smaller than the true
moving row width. -/
theorem off_fresh_deep_choose_fixed_mixing_power :
    ∃ k : ℕ,∀ᶠ N : ℕ in atTop,
      let q := (N:ℝ)^(-offDeepA)+(N:ℝ)^(-(offDeepA/(8*((2^(offDeepJ+1):ℕ):ℝ))))
      (N:ℝ)*q^(k+1)≤(N:ℝ)^(-1:ℝ) := by
  let γ := offDeepA/(8*((2^(offDeepJ+1):ℕ):ℝ))
  have hγ : 0<γ := by norm_num [γ,offDeepA,offDeepJ]
  have hγA : γ≤offDeepA := by norm_num [γ,offDeepA,offDeepJ]
  obtain ⟨k,hk⟩ := exists_nat_ge ((4:ℝ)/γ)
  have hk' : 4≤(k:ℝ)*γ := (div_le_iff₀ hγ).mp hk
  have hBig := (tendsto_rpow_atTop (show 0<γ/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)
  refine ⟨k,?_⟩
  filter_upwards [hBig.eventually_ge_atTop (2:ℝ),eventually_ge_atTop (1:ℕ)] with N hNγ hN
  intro q
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hγN : (N:ℝ)^(-offDeepA)≤(N:ℝ)^(-γ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hSmall : q≤(N:ℝ)^(-γ/2) := by
    have hq : q≤2*(N:ℝ)^(-γ) := by dsimp [q,γ] at hγN ⊢; linarith
    refine hq.trans ?_
    change (2:ℝ)≤(N:ℝ)^(γ/2) at hNγ
    have h := mul_le_mul_of_nonneg_right hNγ (Real.rpow_nonneg hN0.le (-γ))
    rw [←Real.rpow_add hN0] at h
    simpa only [show γ/2 + -γ = -γ/2 by ring] using h
  have hQ0 : 0≤q := by unfold q; positivity
  have hPower : q^(k+1)≤(N:ℝ)^(-2:ℝ) := by
    refine (pow_le_pow_left₀ hQ0 hSmall (k+1)).trans ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    push_cast
    nlinarith only [hk',hγ]
  refine (mul_le_mul_of_nonneg_left hPower hN0.le).trans_eq ?_
  calc
    (N:ℝ)*(N:ℝ)^(-2:ℝ) = (N:ℝ)^(1:ℝ)*(N:ℝ)^(-2:ℝ) := by rw [Real.rpow_one]
    _ = _ := by
      rw [←Real.rpow_add hN0]
      norm_num

#print axioms off_fresh_spoke_degree_le_complete_vertex_count
#print axioms off_fresh_deep_choose_fixed_mixing_power
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
