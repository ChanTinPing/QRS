module

public import BookPrivateCavitySameMStaticTrueDegreeGateDerivativeCompare
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open MeasureTheory
open scoped Classical
noncomputable section

theorem degree_gate_derivatives_congr {ι : Type*} [DecidableEq ι]
    (q r : Finset ι→ℝ) (A B : List ι) (S U : Finset ι)
    (h : degreeGateMean q A S=degreeGateMean r B U) :
    degreeGateSlope q A S=degreeGateSlope r B U ∧ degreeGateCurv q A S=degreeGateCurv r B U := by
  have hs : degreeGateSlope q A S=degreeGateSlope r B U := by
    funext a
    have hL := degree_gate_mean_hasDerivAt q A S a
    rw [h] at hL
    exact hL.unique (degree_gate_mean_hasDerivAt r B U a)
  refine ⟨hs,?_⟩
  funext a
  have hL := degree_gate_slope_hasDerivAt q A S a
  rw [hs] at hL
  exact hL.unique (degree_gate_slope_hasDerivAt r B U a)

def degreeGateSyncSlope (s : DegreeGateCoverChart) (T : Finset Offer) (e : Edge)
    (m : Offer→Bool) (t : Offer) (j : ℕ) (a : ℝ) : ℝ :=
  degreeGateSlope (fun S=>degreeGateFiniteRootPruned s T e m S j)
    (degreeGateSameType (degreeGateLayers T s j) t).toList ∅ a

def degreeGateSyncCurv (s : DegreeGateCoverChart) (T : Finset Offer) (e : Edge)
    (m : Offer→Bool) (t : Offer) (j : ℕ) (a : ℝ) : ℝ :=
  degreeGateCurv (fun S=>degreeGateFiniteRootPruned s T e m S j)
    (degreeGateSameType (degreeGateLayers T s j) t).toList ∅ a

theorem degree_gate_sync_derivatives_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) (t : Offer)
    {d j : ℕ} (hdj : d+1≤j) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    let k := (degreeGateSameType (degreeGateLayers T s j) t).card
    let R := degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d
    |degreeGateSyncSlope s T e m t j a-degreeGateSyncSlope s T e m t (d+1) a| ≤(k:ℝ)*(2*R) ∧
    |degreeGateSyncCurv s T e m t j a-degreeGateSyncCurv s T e m t (d+1) a| ≤(k.choose 2:ℝ)*(8*R) := by
  intro k R
  let u := degreeGateLayers T s (d+1)
  let v := degreeGateLayers T s j
  let A := (degreeGateSameType v t).toList
  let B := (degreeGateSameType u t).toList
  let q := fun S=>degreeGateFiniteRootPruned s T e m S (d+1)
  let r := fun S=>degreeGateFiniteRootPruned s T e m S j
  let q' := fun S=>q (S∩u.roster)
  have hMarg : degreeGateMean q' A ∅ = degreeGateMean q B ∅ := by
    funext a
    dsimp only [q']
    rw [degree_gate_mean_restrict,empty_inter]
    exact degree_gate_mean_perm q
      (degree_gate_same_type_restrict (degree_gate_layers_extends s T hdj) t) ∅ a
  obtain ⟨hSlope,hCurv⟩ := degree_gate_derivatives_congr q' q A B ∅ ∅ hMarg
  have hF (S : Finset Offer) (hS : S⊆∅∪A.toFinset) : |r S-q' S|≤R := by
    simp only [empty_union,A,toList_toFinset] at hS
    exact degree_gate_finite_root_pruned_approx μ s T hs e he m hdj S
      (hS.trans (filter_subset _ _))
  have hAS : A.length=k := length_toList _
  have hhS := degree_gate_slope_abs_support r q' A ∅ a R ha ha1 hF
  have hhC := degree_gate_curv_abs_support r q' A ∅ a R ha ha1 hF
  rw [hSlope,hAS] at hhS
  rw [hCurv,hAS] at hhC
  exact ⟨hhS,hhC⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
