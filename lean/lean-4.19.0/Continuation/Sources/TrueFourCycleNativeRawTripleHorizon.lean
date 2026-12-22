module

-- Unverified source: joint continuity of the actual same-tape three reads.
public import TrueFourCycleNativeConnectedHorizonContinuous
@[expose] public section

/-! Raw connected probabilities at three heterogeneous deadlines are
continuous, not just measurable. This uses one actual finite tape,
with clocks atomless at the three deterministic deadlines. It does
not replace that tape by three independent marginal calls. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem native_physical_read_locally_constant {d : ℕ} {S : Finset Offer} (label : Fin d≃S)
    (G : Graph) (e : Edge) (x : Fin d→ℝ) (t : ℝ) (hNo : ∀ j,x j≠t) :
    ∀ᶠ s in 𝓝 t,physicalRootFunction label G e s x=physicalRootFunction label G e t x := by
  have hC : ∀ᶠ s in 𝓝 t,∀ j : Fin d,(s<x j ↔ t<x j) := by
    rw [Filter.eventually_all]
    intro j
    exact (native_marked_deterministic_threshold_locally_constant (x j) t (hNo j)).mono
      (fun _ hs=>hs.2)
  filter_upwards [hC] with s hs
  unfold physicalRootFunction offSurvival
  let c := rosterClock S (fun j=>x (label.symm j))
  have hOrder : openedOrder S.toList c s=openedOrder S.toList c t := by
    unfold openedOrder
    congr 1
    apply List.filter_congr
    intro J hJ
    have hj := Finset.mem_toList.mp hJ
    simp only [c,rosterClock,dite_eq_left hj]
    exact Bool.decide_congr (by simpa only [not_lt] using not_congr (hs (label.symm ⟨J,hj⟩)))
  change pind (e∈ (scan G (openedOrder S.toList c s)).1)=
    pind (e∈(scan G (openedOrder S.toList c t)).1)
  rw [hOrder]

theorem native_physical_triple_connected_continuous {d : ℕ} {S : Finset Offer}
    (label : Fin d≃S) (G : Graph) (e : Fin 3→Edge) :
    Continuous (fun t : Fin 3→ℝ=>rootTripleConnected clockMeasure
      (physicalRootFunction label G (e 0) (t 0)) (physicalRootFunction label G (e 1) (t 1))
      (physicalRootFunction label G (e 2) (t 2))) := by
  let μ : Measure (Fin d→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let A (j : Fin 3) (t : Fin 3→ℝ) (x : Fin d→ℝ) := physicalRootFunction label G (e j) (t j) x
  have hA (j : Fin 3) (t : Fin 3→ℝ) : Measurable (A j t) := measurable_physicalRootFunction _ _ _ _
  have hB (j : Fin 3) (t : Fin 3→ℝ) (x : Fin d→ℝ) : |A j t x|≤1 :=
    physicalRootFunction_abs_bound _ _ _ _ _
  have hAgree (t : Fin 3→ℝ) : ∀ᵐ x ∂μ,∀ j,
      ∀ᶠ s in 𝓝 t,A j s x=A j t x := by
    rw [ae_all_iff]
    intro j
    have hNo : ∀ᵐ x ∂μ,∀ a,x a≠t j := by
      rw [ae_all_iff]
      intro a
      exact Measure.ae_eval_ne (fun _ : Fin d=>clockMeasure) a (t j)
    filter_upwards [hNo] with x hx
    exact (continuous_apply j).continuousAt (native_physical_read_locally_constant label G (e j) x (t j) hx)
  have hMean (j : Fin 3) : Continuous (fun t=>rootMean clockMeasure (A j t)) :=
    continuous_iff_continuousAt.mpr (fun t=>native_marked_integral_continuousAt_of_local_agreement
      μ (A j) t (hA j) 1 (hB j) ((hAgree t).mono (fun _ hx=>hx j)))
  have hProd (t : Fin 3→ℝ) (x : Fin d→ℝ) : |A 0 t x*A 1 t x*A 2 t x|≤1 := by
    simp only [abs_mul]
    calc
      _ ≤ (1:ℝ)*1*1 := mul_le_mul
          (mul_le_mul (hB 0 t x) (hB 1 t x) (abs_nonneg _) zero_le_one)
          (hB 2 t x) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hJoint : Continuous (fun t=>∫ x,A 0 t x*A 1 t x*A 2 t x ∂μ) :=
    continuous_iff_continuousAt.mpr (fun t=>native_marked_integral_continuousAt_of_local_agreement
      μ _ t (fun s=>((hA 0 s).mul (hA 1 s)).mul (hA 2 s)) 1 hProd (by
        filter_upwards [hAgree t] with x hx
        filter_upwards [hx 0,hx 1,hx 2] with s h₀ h₁ h₂
        rw [h₀,h₁,h₂]))
  exact hJoint.sub (((hMean 0).mul (hMean 1)).mul (hMean 2))

theorem native_disabled_connected_all_horizons_continuous (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (h : PrefixTrace (lowerCommonSteps n)) :
    Continuous (fun t=>nativeDisabledConnectedAtPrefix n T roots t h) := by
  classical
  unfold nativeDisabledConnectedAtPrefix
  dsimp only
  split
  · exact native_physical_triple_connected_continuous
      (Fintype.equivFin (OfferType
        (seedDisabledCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h) T))).symm
      (host (physicalCompleteGraph n) h) (fun j=>(roots j).val)
  · exact continuous_const

#print axioms native_disabled_connected_all_horizons_continuous
end
end JSP960.TrueFourCycle
