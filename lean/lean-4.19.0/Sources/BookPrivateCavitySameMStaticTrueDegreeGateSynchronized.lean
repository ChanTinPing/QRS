module

public import BookPrivateCavitySameMStaticTrueDegreeGateBernoulliRestriction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open MeasureTheory Filter
open scoped Topology Classical
noncomputable section

def degreeGateSyncPay (s : DegreeGateCoverChart) (T : Finset Offer) (e : Edge)
    (m : Offer→Bool) (t : Offer) (j : ℕ) (a : ℝ) : ℝ :=
  degreeGateMean (fun S=>degreeGateFiniteRootPruned s T e m S j)
    (degreeGateSameType (degreeGateLayers T s j) t).toList ∅ a

theorem degree_gate_same_type_restrict {u v : DegreeGateCoverChart}
    (h : DegreeGateExtends u v) (t : Offer) :
    ((degreeGateSameType v t).toList.filter (fun q=>decide (q∈u.roster))).Perm
      (degreeGateSameType u t).toList := by
  apply (List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).mpr
  intro q
  simp only [List.mem_filter,mem_toList,decide_eq_true_eq,degreeGateSameType,mem_filter]
  constructor
  · rintro ⟨⟨_,ht⟩,hU⟩
    exact ⟨hU,(h.tag_eq q hU).symm.trans ht⟩
  · rintro ⟨hU,ht⟩
    exact ⟨⟨h.roster_sub hU,(h.tag_eq q hU).trans ht⟩,hU⟩

/-- Genuine gated finite-cover approximation, uniform for a in [0,1].
The pre-deleted states in the two Bernoulli averages are coupled by
exact restriction, not by assuming that the retained graph is iid. -/
theorem degree_gate_sync_finite_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) (t : Offer)
    {d j : ℕ} (hdj : d+1≤j) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    |degreeGateSyncPay s T e m t j a-degreeGateSyncPay s T e m t (d+1) a| ≤
      degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d := by
  let u := degreeGateLayers T s (d+1)
  let v := degreeGateLayers T s j
  let A := (degreeGateSameType v t).toList
  let q := fun S=>degreeGateFiniteRootPruned s T e m S (d+1)
  let r := fun S=>degreeGateFiniteRootPruned s T e m S j
  have hMarg :
      degreeGateMean (fun S=>q (S∩u.roster)) A ∅ a =
        degreeGateSyncPay s T e m t (d+1) a := by
    rw [degree_gate_mean_restrict,empty_inter]
    exact degree_gate_mean_perm q
      (degree_gate_same_type_restrict (degree_gate_layers_extends s T hdj) t) ∅ a
  rw [←hMarg]
  exact degree_gate_mean_abs_support r (fun S=>q (S∩u.roster)) A ∅ a _ ha ha1 (fun S hS=>by
    simp only [empty_union,A,toList_toFinset] at hS
    have hSV : S⊆v.roster := hS.trans (filter_subset _ _)
    exact degree_gate_finite_root_pruned_approx μ s T hs e he m hdj S hSV)

theorem degree_gate_sync_limit_exists (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) (t : Offer) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    ∃ L : ℝ,Tendsto (fun j=>degreeGateSyncPay s T e m t j a) atTop (𝓝 L) ∧
      ∀ d,|degreeGateSyncPay s T e m t (d+1) a-L|≤
        degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d := by
  let F := fun j=>degreeGateSyncPay s T e m t j a
  let R := degreeGateTail (T.card:ℝ) (3*(T.card:ℝ))
  have hR : Tendsto R atTop (𝓝 0) := degree_gate_tail_tendsto_zero _ _ (by positivity) (by positivity)
  have hBound {d j : ℕ} (hdj : d+1≤j) : |F j-F (d+1)|≤R d :=
    degree_gate_sync_finite_approx μ s T hs e he m t hdj a ha ha1
  have hC : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (hR.eventually (Iio_mem_nhds hε))
    refine ⟨J+1,fun d hd j hj=>?_⟩
    rw [Real.dist_eq]
    by_cases h : j≤d
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      exact (hBound h).trans_lt (hJ i (by omega))
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
      rw [abs_sub_comm]
      exact (hBound (show i+1≤j by omega)).trans_lt (hJ i (by omega))
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨q,hq,fun d=>?_⟩
  rw [abs_sub_comm]
  have hh : Tendsto (fun j=>|F j-F (d+1)|) atTop (𝓝 |q-F (d+1)|) := (hq.sub tendsto_const_nhds).abs
  exact le_of_tendsto hh ((eventually_ge_atTop (d+1)).mono (fun j hj=>hBound hj))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
