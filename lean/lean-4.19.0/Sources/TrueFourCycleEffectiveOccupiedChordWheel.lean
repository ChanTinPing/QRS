module

public import TrueFourCycleEffectiveShortOccupiedNativeMean
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

def effectiveRimChordIndex (r : ℕ) :=
  {x : Fin (r+3)×Fin (r+3) // x.1≠x.2 ∧ rimNext x.1≠x.2 ∧ rimNext x.2≠x.1}

instance (r : ℕ) : Fintype (effectiveRimChordIndex r) := by unfold effectiveRimChordIndex; infer_instance

def effectiveWheelChordRoster (N r : ℕ) := effectiveWheelRoster N r×effectiveRimChordIndex r

instance (N r : ℕ) : Fintype (effectiveWheelChordRoster N r) := by unfold effectiveWheelChordRoster; infer_instance

def effectiveRimChord {N r : ℕ} (w : effectiveWheelChordRoster N r) : Edge :=
  edge (w.1.2.rim w.2.1.1).1 (w.1.2.rim w.2.1.2).1

def effectiveWheelChordEdges {N r : ℕ} (w : effectiveWheelChordRoster N r) : Finset Edge :=
  insert (effectiveRimChord w) (effectiveWheelRosterEdges w.1)

theorem effective_rim_chord_outside_wheel {N r : ℕ} (w : effectiveWheelChordRoster N r) :
    effectiveRimChord w∉effectiveWheelRosterEdges w.1 := by
  let i := w.2.1.1
  let j := w.2.1.2
  let p := w.1.2
  have hIJ : i≠j ∧ rimNext i≠j ∧ rimNext j≠i := w.2.2
  intro h
  change edge (p.rim i).1 (p.rim j).1∈wheelSpokes p ∪ wheelRim p at h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨k,_,hk⟩ := Finset.mem_map.mp h
    change edge w.1.1.1 (p.rim k).1 = edge (p.rim i).1 (p.rim j).1 at hk
    rcases edge_eq_iff.mp hk with h|h
    · exact p.noHub i h.1.symm
    · exact p.noHub j h.1.symm
  · obtain ⟨k,_,hk⟩ := Finset.mem_map.mp h
    change edge (p.rim k).1 (p.rim (rimNext k)).1 = edge (p.rim i).1 (p.rim j).1 at hk
    rcases edge_eq_iff.mp hk with h|h
    · have h₁ := p.rim.injective (Fin.ext h.1)
      have h₂ := p.rim.injective (Fin.ext h.2)
      exact hIJ.2.1 (h₁ ▸ h₂)
    · have h₁ := p.rim.injective (Fin.ext h.1)
      have h₂ := p.rim.injective (Fin.ext h.2)
      exact hIJ.2.2 (h₁ ▸ h₂)

theorem effective_wheel_chord_card {N r : ℕ} (w : effectiveWheelChordRoster N r) :
    (effectiveWheelChordEdges w).card=2*(r+3)+1 := by
  unfold effectiveWheelChordEdges
  rw [Finset.card_insert_of_not_mem (effective_rim_chord_outside_wheel w),effective_wheel_roster_size]

theorem effective_wheel_chord_valid {N r : ℕ} (w : effectiveWheelChordRoster N r) :
    bflMomentSeedValid (range N) (effectiveWheelChordEdges w) := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl|he
  · apply effective_valid_ordered_edge (w.1.2.rim _).isLt (w.1.2.rim _).isLt
    intro h
    exact w.2.2.1 (w.1.2.rim.injective (Fin.ext h))
  · exact effective_wheel_roster_valid w.1 e he

theorem effective_wheel_chord_roster_card (N r : ℕ) :
    Fintype.card (effectiveWheelChordRoster N r)≤N^(r+4)*(r+3)^2 := by
  have h := Fintype.card_le_of_injective (fun x : effectiveRimChordIndex r=>x.1)
    (fun _ _=>Subtype.ext)
  have hh : Fintype.card (effectiveRimChordIndex r)≤(r+3)^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using h
  change Fintype.card (effectiveWheelRoster N r×effectiveRimChordIndex r)≤_
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (effective_wheel_roster_card N r) hh

def effectiveCountChordedWheels (N r : ℕ) (G : Graph) : ℝ :=
  ∑ w : effectiveWheelChordRoster N r,hostSeedIndicator (effectiveWheelChordEdges w) G

theorem effective_chorded_wheels_guarded_mean_of_spread
    (N r : ℕ) (T : Finset Offer) (good : ℕ→Graph→Prop) (G : Graph) (n : ℕ) {p χ : ℝ}
    (hp : 0≤p) (hχ : 0≤χ)
    (hSpread : ∀ F : Finset Edge,F.card=2*(r+3)+1 → guardedSeedSurvival T F good n 0 G ≤ χ*p^F.card) :
    guardedHostMean T good (effectiveCountChordedWheels N r) n 0 G ≤
      χ*((r+3:ℕ):ℝ)^2*N*((N:ℝ)*p^2)^(r+3)*p := by
  unfold effectiveCountChordedWheels
  rw [guardedHostMean_finite_sum]
  simp_rw [guardedHostMean_seed]
  calc
    _ ≤ ∑ _ : effectiveWheelChordRoster N r,χ*p^(2*(r+3)+1) := by
      refine Finset.sum_le_sum fun w _=>?_
      have h := hSpread (effectiveWheelChordEdges w) (effective_wheel_chord_card w)
      simpa only [effective_wheel_chord_card] using h
    _ ≤ ((N:ℝ)^(r+4)*((r+3:ℕ):ℝ)^2)*(χ*p^(2*(r+3)+1)) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast effective_wheel_chord_roster_card N r) (by positivity)
    _ = _ := by rw [pow_succ p, mul_pow,←pow_mul,pow_succ' (N:ℝ)]; ring

#print axioms effective_chorded_wheels_guarded_mean_of_spread
end
end JSP960.TrueFourCycle

