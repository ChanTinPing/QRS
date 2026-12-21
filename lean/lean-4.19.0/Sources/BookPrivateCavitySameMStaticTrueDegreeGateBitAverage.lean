module

public import BookPrivateCavitySameMStaticTrueDegreeGateBitMass
public import BookPrivateCavitySameMStaticTrueDegreeGateBernoulliMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

theorem degree_gate_actual_bit_weight (G : DegreeGateCoverChart) (τ : Offer) (a : ℝ≥0∞)
    (ha : a≤1) (b : {t // t∈G.roster}→Bool)
    (hb : degreeGateSelection G b⊆degreeGateSameType G τ) :
    (degreeGateHostBitLaw G τ a {b}).toReal =
      degreeGateSelectionWeight a.toReal (degreeGateSameType G τ) (degreeGateSelection G b) := by
  change (degreeGatePhysicalBits G τ a {b}).toReal=_
  rw [degree_gate_physical_bit_singleton G τ a ha b,ENNReal.toReal_prod]
  let f (q : Offer) : ℝ := if G.physical q=τ then
    (if q∈degreeGateSelection G b then a.toReal else 1-a.toReal) else 1
  have hTerm (j : {t // t∈G.roster}) :
      (if b j then (if G.physical j.1=τ then a else 0)
        else 1-(if G.physical j.1=τ then a else 0)).toReal=f j.1 := by
    by_cases h : G.physical j.1=τ
    · cases hB : b j <;> simp [h,hB,f,degree_gate_selection_test,ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top]
    · have hB : b j=false := by
        cases ht : b j
        · rfl
        · have hSel := hb ((degree_gate_selection_test G b j).mpr ht)
          exact False.elim (h ((mem_filter.mp hSel).2))
      simp [h,hB,f]
  rw [Finset.prod_congr rfl (fun j _=>hTerm j)]
  rw [←Finset.prod_subtype G.roster (fun _=>Iff.rfl) f]
  unfold degreeGateSelectionWeight degreeGateSameType
  rw [Finset.prod_filter]

def degreeGateValidPatternEquiv (G : DegreeGateCoverChart) (τ : Offer) :
    {b : ({t // t∈G.roster}→Bool) // degreeGateSelection G b⊆degreeGateSameType G τ} ≃
    {S // S∈(degreeGateSameType G τ).powerset} where
  toFun b := ⟨degreeGateSelection G b.1,mem_powerset.mpr b.2⟩
  invFun S := ⟨fun t=>decide (t.1∈S.1),by
    intro t ht
    obtain ⟨htr,hh⟩ := (degree_gate_mem_selection _ _ _).mp ht
    exact mem_powerset.mp S.2 (of_decide_eq_true hh)⟩
  left_inv b := by
    apply Subtype.ext
    funext t
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using degree_gate_selection_test G b.1 t
  right_inv S := by
    apply Subtype.ext
    ext t
    change t∈degreeGateSelection G (fun j=>decide (j.1∈S.1)) ↔ t∈S.1
    rw [degree_gate_mem_selection]
    constructor
    · rintro ⟨_,h⟩
      exact of_decide_eq_true h
    · intro h
      exact ⟨(mem_filter.mp (mem_powerset.mp S.2 h)).1,decide_eq_true h⟩

set_option maxHeartbeats 600000 in
theorem degree_gate_actual_bit_average (G : DegreeGateCoverChart) (τ : Offer) (a : ℝ≥0∞)
    (ha : a≤1) (q : Finset Offer→ℝ) :
    (∑ b : {t // t∈G.roster}→Bool,
      (degreeGateHostBitLaw G τ a {b}).toReal*q (degreeGateSelection G b)) =
      degreeGateMean q (degreeGateSameType G τ).toList ∅ a.toReal := by
  let I := {t // t∈G.roster}
  let gate (b : I→Bool) := (degreeGateHostBitLaw G τ a {b}).toReal*q (degreeGateSelection G b)
  let V (b : I→Bool) := degreeGateSelection G b⊆degreeGateSameType G τ
  have hGate (b : I→Bool) (_ : b∈univ) : gate b≠0 → V b := by
    intro h
    by_contra hn
    have hBad : degreeGateHostBitLaw G τ a {b}=0 := degree_gate_invalid_pattern_null G τ a ha b hn
    exact h (by simp [gate,hBad])
  have hF : ∑ b∈univ.filter V,gate b = ∑ b : I→Bool,gate b :=
    Finset.sum_subset (filter_subset _ _) (fun b _ hb=>by
      by_contra hz
      exact hb (mem_filter.mpr ⟨mem_univ _,hGate b (mem_univ _) hz⟩))
  change ∑ b : I→Bool,gate b = _
  rw [←hF,←Finset.sum_subtype_eq_sum_filter,degree_gate_mean_is_bernoulli_sum q _
    (Finset.nodup_toList _) ∅ a.toReal,toList_toFinset]
  simp only [empty_union]
  have hU : (Finset.univ : Finset (I→Bool)).subtype V=Finset.univ := by
    ext b
    simp
  rw [hU]
  conv_rhs => rw [←Finset.sum_coe_sort]
  exact Fintype.sum_equiv (degreeGateValidPatternEquiv G τ) (fun b : Subtype V=>gate b.1)
    (fun S=>degreeGateSelectionWeight a.toReal (degreeGateSameType G τ) S.1*q S.1) (by
      intro b
      change (degreeGateHostBitLaw G τ a {b.1}).toReal*q (degreeGateSelection G b.1) =
        degreeGateSelectionWeight a.toReal (degreeGateSameType G τ) (degreeGateSelection G b.1)*q (degreeGateSelection G b.1)
      rw [degree_gate_actual_bit_weight G τ a ha b.1 b.2])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
