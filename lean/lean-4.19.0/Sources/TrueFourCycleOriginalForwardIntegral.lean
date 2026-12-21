module

public import TrueFourCycleForwardOuterMoment
public import TrueFourCycleForwardGoodPairs
@[expose] public section

/-! Exact bridge from the original raw clock pair events to the
quadratic Efron--Stein cascade input. No conditioning of the raw
array on the low-excess gate occurs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_ever_faces_are_host_faces {g : Graph} {d : ℕ} {os : List Offer}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (r : OfferType os×Bool→ℝ) :
    trueForwardEverFaces g label i r⊆g.toFinset := by
  intro e he
  obtain ⟨U,hU,hE⟩ := (mem_used_delete_faces _ _).mp he
  have hR := (actualActiveDeleteTrace_sublist _ _).subset hU
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hR
  have hEligible := hinit _ (List.mem_toFinset.mp (label q.1).property)
  exact List.mem_toFinset.mpr ((eligible_iff_edges.mp hEligible) e (List.mem_toFinset.mp hE))

def nativeHostEverFaces {d : ℕ} {os : List Offer} (g : Graph)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ) : Finset (HostEdge g) := by
  classical
  exact Finset.univ.filter (fun e => e.val∈trueForwardEverFaces g label i r)

theorem nativeHostEverFaces_card {g : Graph} {d : ℕ} {os : List Offer}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (r : OfferType os×Bool→ℝ) :
    (nativeHostEverFaces g label i r).card=(trueForwardEverFaces g label i r).card := by
  classical
  let val : HostEdge g ↪ Edge := ⟨Subtype.val,Subtype.val_injective⟩
  have hEq : (nativeHostEverFaces g label i r).map val=trueForwardEverFaces g label i r := by
    ext e
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hp).2
    · intro h
      let p : HostEdge g := ⟨e,native_ever_faces_are_host_faces hinit label i r h⟩
      exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  rw [←hEq,Finset.card_map]

theorem native_ever_faces_eq_actual_ever {d : ℕ} {os : List Offer} (g : Graph)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ) :
    everDeleteDifference (g.toFinset,g.toFinset)
      (trueResampleSchedule (fun j => (label j).val) i (nativeForwardClock label r)) =
        trueForwardEverFaces g label i r := by
  rw [ever_delete_difference_exact_union]
  simp only [actualDeleteDifference,Finset.sdiff_self,Finset.empty_union,trueForwardEverFaces]

set_option maxHeartbeats 1200000 in
theorem actual_suffix_repivot_square_from_original_forward_pair_mass
    {g : Graph} {d : ℕ} {os : List Offer}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (hCanon : Canonical g)
    (n : ℕ) (label : Fin d ≃ OfferType os) (i : Fin d)
    (good : Set (OfferType os×Bool→ℝ))
    (hI : ∀ r∈good,Function.Injective r) :
    let ν : Measure (OfferType os×Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let η : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure clockMeasure
    let lab := fun j => (label j).val
    let pair (p : HostEdge g×HostEdge g) := {r | r∈good ∧
      p.1.val∈trueForwardEverFaces g label i r ∧ p.2.val∈trueForwardEverFaces g label i r}
    (∫ x,(c4PhaseRepivot n d g lab i x)^2 ∂η) ≤
      (∑ p,(ν (pair p)).toReal)+(2*(Fintype.card (Sym2 (Fin n)):ℝ))^2*(ν goodᶜ).toReal := by
  classical
  intro ν η lab pair
  let lift : Fin d×Bool ↪ OfferType os×Bool :=
    ⟨fun uv => (label uv.1,uv.2),fun u v h =>
      Prod.ext (label.injective (congrArg (fun p : OfferType os×Bool => p.1) h))
        (congrArg (fun p : OfferType os×Bool => p.2) h)⟩
  have hPost : MeasurePreserving (nativeForwardClock label) ν η :=
    clock_marginal_embedding clockMeasure lift
  have hMeas := c4_phase_repivot_measurable n d g lab i
  have hInt := integral_map (μ:=ν) hPost.measurable.aemeasurable (hMeas.pow_const 2).aestronglyMeasurable
  rw [hPost.map_eq] at hInt
  rw [hInt]
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hMain := integrate_square_via_outer_pair_events ν (nativeHostEverFaces g label i) goodᶜ
    (c4PhaseRepivot n d g lab i ∘ nativeForwardClock label) (hMeas.comp hPost.measurable)
    (2*(Fintype.card (Sym2 (Fin n)):ℝ)) ?_ ?_
  · simpa only [Function.comp_apply,pair,nativeHostEverFaces,Finset.mem_filter,Finset.mem_univ,true_and,
      Set.mem_compl_iff,not_not] using hMain
  · intro r
    let x := nativeForwardClock label r
    let G := c4PhaseOutput n d g lab (hybrid x d)
    let K := c4PhaseOutput n d g lab (hybrid (pointSwap i x) d)
    change |(((G\K).card+(K\G).card:ℕ):ℝ)|≤_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h₁ := (G\K).card_le_univ
    have h₂ := (K\G).card_le_univ
    have h : (G\K).card+(K\G).card≤2*(Fintype.card (Sym2 (Fin n))) := by omega
    exact_mod_cast h
  · intro r hR
    have hr : r∈good := by simpa only [Set.mem_compl_iff,not_not] using hR
    have hNon : 0≤c4PhaseRepivot n d g lab i (nativeForwardClock label r) := Nat.cast_nonneg _
    rw [Function.comp_apply,abs_of_nonneg hNon,nativeHostEverFaces_card hinit,
      ←native_ever_faces_eq_actual_ever]
    exact physical_ever_cost_bound n g hg hCanon lab i _ (nativeForwardClock_injective label r (hI r hr))

end
end JSP960.TrueFourCycle
