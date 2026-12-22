module

public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusGeometry
public import CriticalQueryPredictableRareStop
@[expose] public section

/-! Uniform fixed-quota row surplus hazard. It is charged at the current
actual seen history, not from a putative independent-edge law. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedSurplusRowCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) : ℝ :=
  ((forestPlantedSurplusSites G T).card:ℝ)*((T.quota:ℝ)/T.state.unseen.card)

theorem forest_probability_indicator_as_mean {A : Type*} [Fintype A]
    (P : FiniteLaw A) (E : A→Prop) :
    probability P E=pathMean P (fun a=>if E a then (1:ℝ) else 0) := by
  classical
  simp only [probability,pathMean,mul_ite,mul_one,mul_zero]

set_option maxHeartbeats 1650000 in
theorem forest_planted_surplus_conditional_rate
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V) (h : List (Arrival (V:=V))) :
    let T := canonicalHistory G T₀ h
    probability (trueComponentKernel G T₀ h) (forestPlantedSurplusAnswer G T)≤
      forestPlantedSurplusRowCost G T := by
  intro T
  let C := forestPlantedSurplusSites G T
  cases he : T.state.queue.current with
  | nil =>
    have hC : C=∅ := by simp [C,forestPlantedSurplusSites,he]
    have hE : (forestPlantedSurplusAnswer G T)=(fun _=>False) := by
      funext a
      cases a with
      | none => rfl
      | some a => cases a <;> simp [forestPlantedSurplusAnswer,show forestPlantedSurplusSites G T=∅ from hC]
    rw [hE,probability_const]
    change 0≤(C.card:ℝ)*((T.quota:ℝ)/T.state.unseen.card)
    positivity
  | cons x old =>
    have hK : trueComponentKernel G T₀ h=
        mapLaw (trueReadSubset T.state.unseen T.quota T.valid (hostHits G x T.state.unseen))
          (fun H=>some (.inl H)) := by
      unfold trueComponentKernel
      change (if T.state.queue.current≠[] then arrivalLaw G (canonicalArrival T)
        else arrivalPointLaw none)=_
      simp [he,canonicalArrival,arrivalLaw]
    have hSub : C⊆hostHits G x T.state.unseen := by
      intro z hz
      have hh := (forest_planted_surplus_sites_iff G T he z).mp hz
      exact mem_filter.mpr ⟨hh.1,hh.2.1⟩
    have hCU : C⊆T.state.unseen := hSub.trans (filter_subset _ _)
    rw [hK,forest_probability_indicator_as_mean,pathMean_mapLaw,trueReadSubset,pathMean_mapLaw,
      pathMean_sliceLaw T.state.unseen T.quota T.valid]
    have hEval (S : Finset V) :
        forestPlantedSurplusAnswer G T (some (.inl (S∩hostHits G x T.state.unseen))) ↔ (S∩C).Nonempty := by
      change ¬Disjoint (S∩hostHits G x T.state.unseen) C ↔ _
      rw [not_disjoint_iff_nonempty_inter,inter_assoc,inter_eq_right.mpr hSub]
    change sliceMean T.state.unseen T.quota (fun S=>if forestPlantedSurplusAnswer G T
      (some (.inl (S∩hostHits G x T.state.unseen))) then (1:ℝ) else 0)≤_
    have hEq : (fun S=>if forestPlantedSurplusAnswer G T
      (some (.inl (S∩hostHits G x T.state.unseen))) then (1:ℝ) else 0)=
        (fun S=>if (S∩C).Nonempty then (1:ℝ) else 0) := by
      funext S
      by_cases h : (S∩C).Nonempty
      · rw [ite_eq_left h,ite_eq_left ((hEval S).mpr h)]
      · rw [ite_eq_right h,ite_eq_right (fun hc=>h ((hEval S).mp hc))]
    rw [hEq]
    exact conditional_mark_collision_bound T.state.unseen C T.quota hCU T.valid

theorem forest_planted_surplus_path_under_budget
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (n : ℕ)
    (h : List (Arrival (V:=V))) (a : ℝ) (ha : 0≤a) :
    let K := trueComponentKernel G T
    let F := canonicalHistory G T
    let bad := fun hs=>forestPlantedSurplusAnswer G (F hs)
    let cost := fun hs=>forestPlantedSurplusRowCost G (F hs)
    probability (pathLaw K h n) (fun w=>anyError bad n h w∧cumulativeCost cost n h w≤a)≤a := by
  exact rare_hit_under_budget (trueComponentKernel G T)
    (fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G T hs))
    (fun hs=>forestPlantedSurplusRowCost G (canonicalHistory G T hs))
    (fun hs=>by unfold forestPlantedSurplusRowCost; positivity)
    (forest_planted_surplus_conditional_rate G T) n h a ha

theorem forest_planted_surplus_row_cost_cap
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (L B : ℕ) (q : ℝ)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (hL : (oldActive T.state).card≤L) (hq : (T.quota:ℝ)/T.state.unseen.card≤q) :
    forestPlantedSurplusRowCost G T≤(L:ℝ)*B*q := by
  have h := (forest_planted_actual_surplus_sites_bound G T B hB).trans (Nat.mul_le_mul_right _ hL)
  have h1 : ((forestPlantedSurplusSites G T).card:ℝ)≤(L:ℝ)*B := by exact_mod_cast h
  exact mul_le_mul h1 hq (by positivity) (by positivity)

#print axioms forest_planted_surplus_conditional_rate
#print axioms forest_planted_surplus_path_under_budget
end
end JSP960.CriticalQuery.FixedSample
