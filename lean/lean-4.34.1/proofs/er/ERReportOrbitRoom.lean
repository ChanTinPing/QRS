module

public import ERReportOrbitStock
@[expose] public section
/-! A corrected stock with the actual room inequality gives a physically
compatible old pool. The witness comes from the actual retained
oriented requests, not from integer stock feasibility assumed by fiat. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A : Type} [Fintype S] [Fintype A] {rev : A → A} {w : S → A} {n t : ℕ}

theorem old_pool_of_orbit_room (hr : Function.Involutive rev) (r : Fin n → A) (u : Fin t → A)
    (room : ∀ a, orbitDemand rev (vector (List.ofFn (orbitOf rev ∘ r))) a +
      demand rev u a ≤ slotCount w a) :
    Nonempty (Pool rev w (fun a => demand rev u a +
      correctedStock rev w u (vector (List.ofFn (orbitOf rev ∘ r))) a)) := by
  have first : Nonempty (BlankOrder rev w r) := by
    apply (has_attachment _ _).mpr
    intro a
    rw [all_slots_blank,← orbitDemand_actual_list rev hr r]
    exact (Nat.le_add_right _ _).trans (room a)
  let d : BlankOrder rev w r := Classical.choice first
  refine ⟨⟨sewBlank hr d,?_⟩⟩
  funext a
  have put := (Pairing.blank rev w).sew_stock d hr a
  change demand rev (asks rev r) a + (sewBlank hr d).stock a = _ at put
  rw [all_slots_blank,← orbitDemand_actual_list rev hr r] at put
  have e := (correctedStock_paths rev w u (fun _ : Unit => a)
    (vector (List.ofFn (orbitOf rev ∘ r))) a (room a)).1
  rw [e]
  exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using put)

/-- Both orders of describing the corrected old inventory agree on the
stock: use any representative of that same realized reversal census. -/
theorem old_pool_of_realized_census (hr : Function.Involutive rev)
    (r₀ : Fin n → A) (u : Fin t → A) (c : Counts (RequestOrbit rev))
    (hc : c = vector (List.ofFn (orbitOf rev ∘ r₀)))
    (room : ∀ a, orbitDemand rev c a + demand rev u a ≤ slotCount w a) :
    Nonempty (Pool rev w (fun a => demand rev u a + correctedStock rev w u c a)) := by
  subst c
  exact old_pool_of_orbit_room hr r₀ u room

/-- The original full stock guard implies the corrected old room after
peeling the actual outward request orbit, paying the pinned slots once. -/
theorem old_room_from_full_stock {I : Type} [Fintype I]
    (u : Fin t → A) (v : I → A) (c cFull : Counts (RequestOrbit rev))
    (hC : cFull = c + vector (List.ofFn (orbitOf rev ∘ u)))
    (room : ∀ a, orbitDemand rev cFull a + slotCount v a ≤
      slotCount (Sum.elim (Sum.elim w u) v) a) :
    ∀ a, orbitDemand rev c a + demand rev u a ≤ slotCount w a := by
  intro a
  have e := room a
  rw [hC,orbitDemand_add,outward_charge,slotCount_sum,slotCount_sum] at e
  omega

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.old_pool_of_realized_census

#print axioms Response.ERLower.ReportFixed.old_room_from_full_stock
