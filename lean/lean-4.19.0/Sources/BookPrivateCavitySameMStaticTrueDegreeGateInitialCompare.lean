module

public import BookPrivateCavitySameMStaticTrueDegreeGateInitialRank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open MeasureTheory
open scoped Classical
noncomputable section

def degreeGateFiniteRootPruned (s : DegreeGateCoverChart) (T : Finset Offer)
    (e : Edge) (m : Offer→Bool) (S : Finset Offer) (j : ℕ) : ℝ :=
  let c := degreeGateLayers T s j
  degreeGateRankMass c.roster (degreeGateFiltered c.graph S).toFinset e m

/-- Actual pre-killed resource configurations may be arbitrary.
Truncating a large cover with all those gates restricted to the
smaller roster costs only one layer in the same factorial bound. -/
theorem degree_gate_finite_root_pruned_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) {d j : ℕ} (hdj : d+1≤j)
    (S : Finset Offer) (hS : S⊆(degreeGateLayers T s j).roster) :
    |degreeGateFiniteRootPruned s T e m S j-
      degreeGateFiniteRootPruned s T e m (S∩(degreeGateLayers T s (d+1)).roster) (d+1)| ≤
      degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d := by
  let u := degreeGateLayers T s (d+1)
  let v := degreeGateLayers T s j
  let p : Offer→Bool := fun t=>decide (t∈u.roster)
  let SS := S∩u.roster
  let G := (degreeGateFiltered v.graph S).toFinset
  let H := (degreeGateFiltered u.graph SS).toFinset
  have hExt : DegreeGateExtends u v := degree_gate_layers_extends s T hdj
  have hOld : DegreeGateExtends (degreeGateLayers T s d) u := degree_gate_layers_extends s T (Nat.le_succ d)
  have hInit (e : Edge) (he : e∈(degreeGateLayers T s d).graph) : e∈G↔e∈H := by
    simp only [G,H,List.mem_toFinset]
    refine (degree_gate_initial_prune_restrict s T hs (le_trans (Nat.le_succ d) hdj) S hS e he).trans ?_
    change e∈degreeGateFiltered v.graph SS ↔ e∈degreeGateFiltered u.graph SS
    have hu := hOld.sub e he
    have hv := hExt.sub e hu
    simp only [degreeGateFiltered,List.mem_filter,decide_eq_true_eq,hu,hv,true_and]
  have hM := degree_gate_physical_initial_rank_tail μ s T hs j d G H e he m
    (fun t=>p t && m t) (fun t ht=>by
      have hh := hOld.roster_sub ht
      simp [p,hh]) hInit
  have hf : (v.roster.toList.filter p).toFinset=u.roster := by
    ext t
    simp only [List.mem_toFinset,List.mem_filter,mem_toList,p,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨hExt.roster_sub h,h⟩⟩
  have hR : degreeGateRankMass v.roster H e (fun t=>p t && m t) =
      degreeGateRankMass u.roster H e m := by
    rw [←toList_toFinset v.roster,degree_gate_rank_mass_filter v.roster.toList (nodup_toList _),hf]
  have hBound : |degreeGateRankMass v.roster G e m -
      degreeGateRankMass v.roster H e (fun t=>p t && m t)| ≤
      degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d := hM
  rw [hR] at hBound
  exact hBound
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
