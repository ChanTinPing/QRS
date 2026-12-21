module

public import TrueFourCycleEffectiveMixedShortDuplicateWord
public import TrueFourCycleEffectiveMixedShortNativeGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set Finset MeasureTheory Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

def effectiveNativeShortDuplicateAmplitude (g : Graph) (u : GraphVertex g)
    (h : ℝ) (θ : CutEdge g→ℝ→ℝ) {p q k r : ℕ} (hr : r+2=p+q+(k+1))
    (x : Fin (r+3)→effectivePhysicalSpoke g u) (U V : ℝ) : ℝ :=
  let T := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
    (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
  let L := fun (i : Fin p) t=>T t (x ⟨i.1,by omega⟩) (x ⟨i.1+1,by omega⟩)
  let R := fun (j : Fin q) t=>T t (x ⟨r+2-j.1,by omega⟩) (x ⟨r+1-j.1,by omega⟩)
  let A := fun (j : Fin (k+1)) t=>T t (x ⟨p+j.1,by omega⟩) (x ⟨p+j.1+1,by omega⟩)
  let B := fun (j : Fin (k+1)) t=>T t (x ⟨p+j.1+1,by omega⟩) (x ⟨p+j.1,by omega⟩)
  effectiveMixedShortDuplicateWord L R A B U V

set_option maxHeartbeats 1700000 in
theorem effective_short_native_duplicate_wheel_mean (p q k r : ℕ) {a : ℝ} (ha : 0<a)
    (hr : r+2=p+q+(k+1)) :
    ∀ᶠ N : ℕ in atTop,
      let h := lowerCommonD N
      ∀ (U V : ℝ),0≤U → 0≤V →
      ∀ (good : Graph→Prop) (w : ∀ G : Graph,effectivePhysicalClosedPath G r h→ℝ),
      (∀ (G : Graph), good G →
        ∃ θ : CutEdge G→ℝ→ℝ,(∀ e,Continuous (θ e)) ∧
          (∀ u t i j,|effectiveWeightedLink (effectivePhysicalLink G u h)
              (effectivePhysicalArrivalRatio G u θ t) (effectivePhysicalRimRatio G u θ t) i j|≤4/h) ∧
          ∀ b,w G b=effectiveNativeShortDuplicateAmplitude G b.1 h θ hr b.2.1 U V) →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (effectivePhysicalWeightedClosedPaths N r h (fun G b=>if good G then w G b else 0))
        (lowerCommonSteps N) 0 (physicalCompleteGraph N) ≤
        2*(4^(p+q+2*(k+1))* (U^p/(p.factorial:ℝ))*(V^q/(q.factorial:ℝ))*
          ((U*V)^(k+1)/((k+1).factorial:ℝ)^2))*(N:ℝ)/h^k := by
  filter_upwards [effective_short_weighted_paths_extra_gate r ha,
    eventually_ge_atTop (12:ℕ)] with N hMean hN
  intro h U V hU hV good w hCfg
  have hD : h=sharedBFLD N (lowerCommonSteps N) := rfl
  have hh : 0<h := by
    rw [hD]
    exact zero_lt_one.trans_le (native_moving_stripe_pointwise N hN _ le_rfl).1
  let E : ℝ := 4^(p+q+2*(k+1))*(U^p/(p.factorial:ℝ))*(V^q/(q.factorial:ℝ))*
          ((U*V)^(k+1)/((k+1).factorial:ℝ)^2)
  let C := E/h^(k+1)
  have hC : 0≤C := by unfold C E; positivity
  have hCap (G : Graph) (b : effectivePhysicalClosedPath G r h) (hg : good G) : |w G b|≤C/h^(r+2) := by
    obtain ⟨θ,hθ,hEnt,hEq⟩ := hCfg G hg
    rw [hEq b]
    let u := b.1
    let T := fun t=>effectiveWeightedLink (effectivePhysicalLink G u h)
      (effectivePhysicalArrivalRatio G u θ t) (effectivePhysicalRimRatio G u θ t)
    have hT (x y) : Continuous (fun t=>T t x y) :=
      (continuous_const.mul (hθ y.1)).mul (effective_physical_rim_ratio_continuous G u θ hθ x y)
    unfold effectiveNativeShortDuplicateAmplitude
    refine (effective_mixed_short_duplicate_word_abs k _ _ _ _ (fun i=>hT _ _) (fun i=>hT _ _)
      (fun i=>hT _ _) (fun i=>hT _ _) hU hV (by positivity : 0≤(4:ℝ)/h)
      (fun i t=>hEnt u t _ _) (fun i t=>hEnt u t _ _) (fun i t=>hEnt u t _ _) (fun i t=>hEnt u t _ _)).trans_eq ?_
    unfold C E
    rw [div_pow,show p+q+2*(k+1)=(k+1)+(r+2) by omega,pow_add h]
    ring
  refine (hMean h C hC good w hCap).trans_eq ?_
  change 2*(E/h^(k+1))*(N:ℝ)*h=2*E*(N:ℝ)/h^k
  rw [pow_succ h]
  field_simp [hh.ne']; ring

#print axioms effective_short_native_duplicate_wheel_mean
end
end JSP960.TrueFourCycle

