module

public import BookPrivateCavitySameMStaticTrueDegreeGateRankRestrict
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly
open MeasureTheory
open scoped Classical
noncomputable section

theorem degree_gate_scan_filter (p m : Offer→Bool) (A : List Offer) (G : Finset Edge) :
    degreeGateSetScan (fun t=>p t && m t) A G=degreeGateSetScan m (A.filter p) G := by
  induction A generalizing G with
  | nil => rfl
  | cons t A ih =>
    cases h : p t
    · have hS : degreeGateSetStep (fun u=>p u && m u) G t=G := by simp [degreeGateSetStep,h]
      change degreeGateSetScan (fun t=>p t && m t) A (degreeGateSetStep _ G t)=_
      rw [hS,ih]
      simp [h]
    · have hS : degreeGateSetStep (fun u=>p u && m u) G t=degreeGateSetStep m G t := by
        simp [degreeGateSetStep,h]
      change degreeGateSetScan (fun t=>p t && m t) A (degreeGateSetStep _ G t)=_
      rw [hS,ih]
      simp only [List.filter_cons,h,ite_true]
      rfl

def degreeGateRankMass (T : Finset Offer) (G : Finset Edge) (e : Edge) (m : Offer→Bool) : ℝ :=
  let I := {t : Offer // t∈T}
  prob (rankOutcomeLaw (Fintype.equivFin I).symm) (degreeGateRankProbe Subtype.val G e m)

set_option maxHeartbeats 900000 in
theorem degree_gate_rank_mass_filter (A : List Offer) (hA : A.Nodup)
    (p m : Offer→Bool) (G : Finset Edge) (e : Edge) :
    degreeGateRankMass A.toFinset G e (fun t=>p t && m t) =
      degreeGateRankMass (A.filter p).toFinset G e m := by
  change prob (rankOutcomeLaw (Fintype.equivFin (OfferType A)).symm)
      (fun ρ=>decide (e∈degreeGateSetScan (fun t=>p t && m t) (rankList ρ) G)) =
    prob (rankOutcomeLaw (Fintype.equivFin (OfferType (A.filter p))).symm)
      (fun ρ=>decide (e∈degreeGateSetScan m (rankList ρ) G))
  simp only [degree_gate_scan_filter]
  exact degree_gate_rank_filter_eq A hA p (fun B=>decide (e∈degreeGateSetScan m B G))

theorem degree_gate_rank_mass_support (T : Finset Offer) (G H V : Finset Edge)
    (e : Edge) (he : e∈V) (m : Offer→Bool)
    (hEq : ∀ o∈V,o∈G↔o∈H) (hV : ∀ t∈T,m t=true → t.edges.toFinset⊆V) :
    degreeGateRankMass T G e m=degreeGateRankMass T H e m := by
  let I := {t : Offer // t∈T}
  unfold degreeGateRankMass
  dsimp only
  apply congrArg (prob (rankOutcomeLaw (Fintype.equivFin I).symm))
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [degreeGateRankProbe,decide_eq_true_eq]
  apply degree_gate_setscan_support m _ V G H hEq ?_ e he
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact hV _ (a i).2

noncomputable def degreeGateFiniteRoot (s : DegreeGateCoverChart) (T : Finset Offer)
    (e : Edge) (m : Offer→Bool) (j : ℕ) : ℝ :=
  let c := degreeGateLayers T s j
  degreeGateRankMass c.roster c.graph.toFinset e m

/-- Cover limits now compare actual finite rank laws at different
depths, not two idealized processes on the same fixed support. Any
common mask, including a gate's forced-positive suppression, is legal. -/
theorem degree_gate_finite_root_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) {d j : ℕ} (hdj : d≤j) :
    |degreeGateFiniteRoot s T e m j-degreeGateFiniteRoot s T e m d| ≤
      (T.card:ℝ)*(3*(T.card:ℝ))^d/((d+1).factorial:ℝ) := by
  let u := degreeGateLayers T s d
  let v := degreeGateLayers T s j
  let p : Offer→Bool := fun t=>decide (t∈u.roster)
  have hExt : DegreeGateExtends u v := degree_gate_layers_extends s T hdj
  have h0 : e∈u.graph := (degree_gate_layers_extends s T (Nat.zero_le d)).sub e he
  have hM := degree_gate_physical_rank_tail μ s T hs j d v.graph.toFinset e he m
    (fun t=>p t && m t) (fun t ht=>by have h : t∈u.roster := ht; simp [p,h])
  have hf : (v.roster.toList.filter p).toFinset=u.roster := by
    ext t
    simp only [List.mem_toFinset,List.mem_filter,mem_toList,p,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨hExt.roster_sub h,h⟩⟩
  have hR : degreeGateRankMass v.roster v.graph.toFinset e (fun t=>p t && m t) =
      degreeGateRankMass u.roster v.graph.toFinset e m := by
    rw [←toList_toFinset v.roster,degree_gate_rank_mass_filter v.roster.toList (nodup_toList _),hf]
  have hS := degree_gate_rank_mass_support u.roster v.graph.toFinset u.graph.toFinset
    u.graph.toFinset e (List.mem_toFinset.mpr h0) m
    (fun x hx=>⟨fun _=>hx,fun z=>List.mem_toFinset.mpr (hExt.sub _ (List.mem_toFinset.mp z))⟩)
    (fun t ht _=>(degree_gate_set_eligible _ _).mpr (u.live t ht))
  have hStep : |degreeGateRankMass v.roster v.graph.toFinset e m -
      degreeGateRankMass v.roster v.graph.toFinset e (fun t=>p t && m t)|≤
      (T.card:ℝ)*(3*(T.card:ℝ))^d/((d+1).factorial:ℝ) := hM
  rw [hR,hS] at hStep
  exact hStep
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
