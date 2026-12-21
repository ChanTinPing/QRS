module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldGroupedCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

/-- A fixed old-tip length and orientation: use the already-priced
true stopped column on each literal coefficient fibre. This replaces
the abstract B in the two-template stopped fold with the original
native coefficient. The geometric input is a per-fibre cardinal
bound, not a second stochastic assumption. -/
theorem off_short_old_stopped_grouped_native_moment (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ shared : Bool,
    ∀ d J : ℕ,∀ dial M Q : ℝ,0≤M → 0≤Q →
    let u := 1+a+b
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    ∀ (A : ℕ→Graph→Finset DegreeGateHostMarkedObject)
      (wheel : Graph→DegreeGateHostMarkedObject→Fin (u+1)→Fin N)
      (pivot : Graph→DegreeGateHostMarkedObject→Fin 3),
    (∀ G,offShortReleaseGood N i G→∀ k∈range J,∀ z∈A k G,
      wheel G z∈offShortAliasFixedLiveWheelBank N u shared ∧
      offShortAliasFixedSeed N u shared (wheel G z)⊆G.toFinset) →
    (∀ G,offShortReleaseGood N i G→∀ k∈range J,∀ z∈A k G,
      |degreeGateNativeMarkedCoefficient N d G 1 dial z|≤Q*degreeGateForkMass h a b (k+1) 1) →
    (∀ G,offShortReleaseGood N i G→∀ q j,
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∃ f : CutEdge G,
        (∀ k∈range J,
          ((((A k G).filter (fun z=>wheel G z=q)).filter (fun z=>pivot G z=j)).card : ℝ) ≤
            M*(h^k*∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f)) ∧
        (∑ k∈range J,(h^k*degreeGateForkMass h a b (k+1) 1)*
          (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f)) ≤
            (((a+b).choose a:ℝ)*h⁻¹^u*S^u)*((3*Real.exp 2)*h)) →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ k∈range J,∑ z∈A k G,|degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N) ≤
      18*Real.exp 2*M*Q*((a+b).choose a:ℝ)*S^u*((N:ℝ)*h) := by
  filter_upwards [off_short_old_actual_stopped_bank_fold a b,eventually_ge_atTop (12:ℕ)] with N hFold hN
  intro i hi shared d J dial M Q hM hQ u h S A wheel pivot hGeom hCoeff hCol
  let B (G : Graph) (q : Fin (u+1)→Fin N) (j : Fin 3) :=
    ∑ k∈range J,∑ z∈((A k G).filter (fun z=>wheel G z=q)).filter (fun z=>pivot G z=j),
      |degreeGateNativeMarkedCoefficient N d G 1 dial z|
  have hPaid := hFold i hi shared M Q hM hQ B
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ _ 0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans (hPaid ?_)
  · have hg' : offShortReleaseGood N i G := by simpa using hg
    dsimp only [B]
    calc
      _ = ∑ k∈range J,∑ q∈offShortAliasFixedLiveWheelBank N u shared,
          hostSeedIndicator (offShortAliasFixedSeed N u shared q) G *
          (∑ j : Fin 3,∑ z∈((A k G).filter (fun z=>wheel G z=q)).filter (fun z=>pivot G z=j),
            |degreeGateNativeMarkedCoefficient N d G 1 dial z|) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact off_short_old_actual_grouped_coefficient N u d G shared dial (A k G) (wheel G) (pivot G)
          (fun z hz=>(hGeom G hg' k hk z hz).1) (fun z hz=>(hGeom G hg' k hk z hz).2)
      _ ≤ _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [←Finset.mul_sum,Finset.sum_comm]
  · intro G hg q j
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    obtain ⟨f,hCard,hSum⟩ := hCol G hg q j
    have hi' : i≤actualCut offDeepEta N := by
      norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
      exact hi
    obtain ⟨_,_,hLo,_⟩ := wheel_integerCut_corridor hN
      (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi'
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hh : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hLo
    have hFork (k : ℕ) : 0≤degreeGateForkMass h a b (k+1) 1 :=
      degree_gate_fork_mass_pos h hh a b (k+1)
    calc
      B G q j ≤ ∑ k∈range J,
          M*(Q*((h^k*degreeGateForkMass h a b (k+1) 1)*
          (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f))) := by
        apply Finset.sum_le_sum
        intro k hk
        let F := ((A k G).filter (fun z=>wheel G z=q)).filter (fun z=>pivot G z=j)
        calc
          (∑ z∈F,|degreeGateNativeMarkedCoefficient N d G 1 dial z|) ≤
              ∑ _z∈F,Q*degreeGateForkMass h a b (k+1) 1 := by
            apply Finset.sum_le_sum
            intro z hz
            exact hCoeff G hg k hk z ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)
          _ = (F.card:ℝ)*(Q*degreeGateForkMass h a b (k+1) 1) := by simp
          _ ≤ _ := (mul_le_mul_of_nonneg_right (hCard k hk) (mul_nonneg hQ (hFork k))).trans_eq
            (by ring)
      _ = M*(Q*(∑ k∈range J,(h^k*degreeGateForkMass h a b (k+1) 1)*
          (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f))) := by
        simp only [Finset.mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hQ) hM).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
