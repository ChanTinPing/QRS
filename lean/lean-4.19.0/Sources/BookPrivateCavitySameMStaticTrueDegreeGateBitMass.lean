module

public import BookPrivateCavitySameMStaticTrueDegreeGateJointMeasure
public import BookPrivateCavitySameMStaticTrueDegreeGateSynchronized
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

def degreeGatePhysicalBits (G : DegreeGateCoverChart) (τ : Offer) (a : ℝ≥0∞) :
    Measure ({t // t∈G.roster}→Bool) :=
  Measure.pi (fun t=>degreeGateBitLaw (if G.physical t.1=τ then a else 0))

def degreeGateSelection (G : DegreeGateCoverChart) (b : {t // t∈G.roster}→Bool) : Finset Offer :=
  G.roster.attach.filter (fun t=>b t=true) |>.image Subtype.val

theorem degree_gate_mem_selection (G : DegreeGateCoverChart) (b : {t // t∈G.roster}→Bool)
    (t : Offer) :
    t∈degreeGateSelection G b ↔ ∃ ht : t∈G.roster,b ⟨t,ht⟩=true := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨j.2,(mem_filter.mp hj).2⟩
  · rintro ⟨ht,hb⟩
    exact mem_image.mpr ⟨⟨t,ht⟩,mem_filter.mpr ⟨mem_attach _ _,hb⟩,rfl⟩

theorem degree_gate_selection_test (G : DegreeGateCoverChart) (b : {t // t∈G.roster}→Bool)
    (t : {t // t∈G.roster}) :
    (t.1∈degreeGateSelection G b) ↔ b t=true := by
  rw [degree_gate_mem_selection]
  exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨t.2,h⟩⟩

theorem degree_gate_physical_bit_singleton (G : DegreeGateCoverChart)
    (τ : Offer) (a : ℝ≥0∞) (ha : a≤1) (b : {t // t∈G.roster}→Bool) :
    degreeGatePhysicalBits G τ a {b} =
      ∏ j : {t // t∈G.roster},
        if b j then (if G.physical j.1=τ then a else 0)
        else 1-(if G.physical j.1=τ then a else 0) := by
  let α (t : {t // t∈G.roster}) := if G.physical t.1=τ then a else 0
  have hB (j : {t // t∈G.roster}) : α j≤1 := by simp only [α]; split_ifs <;> simp_all
  letI : ∀ j, Fact (α j≤1) := fun j=>⟨hB j⟩
  letI : ∀ j, IsProbabilityMeasure (degreeGateBitLaw (α j)) := fun _=>inferInstance
  letI : ∀ j, SigmaFinite (degreeGateBitLaw (α j)) := fun _=>inferInstance
  have hSet : ({b} : Set ({t // t∈G.roster}→Bool))=
      Set.univ.pi (fun j=>{b j}) := by
    ext q
    simp [funext_iff]
  change Measure.pi (fun j=>degreeGateBitLaw (α j)) _=_
  rw [hSet,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hType : G.physical j.1=τ <;> cases ht:b j <;>
    simp [degreeGateBitLaw,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,ht,α,hType]

theorem degree_gate_invalid_pattern_null (G : DegreeGateCoverChart)
    (τ : Offer) (a : ℝ≥0∞) (ha : a≤1) (b : {t // t∈G.roster}→Bool)
    (h : ¬degreeGateSelection G b⊆degreeGateSameType G τ) :
    degreeGatePhysicalBits G τ a {b}=0 := by
  have hbad : ¬∀ t∈degreeGateSelection G b,t∈degreeGateSameType G τ := h
  push_neg at hbad
  obtain ⟨t,ht,hT⟩ := hbad
  obtain ⟨ht',hB⟩ := (degree_gate_mem_selection G b t).mp ht
  have hne : G.physical t≠τ := fun h=>hT (mem_filter.mpr ⟨ht',h⟩)
  rw [degree_gate_physical_bit_singleton G τ a ha b]
  apply Finset.prod_eq_zero (i:=⟨t,ht'⟩) (Finset.mem_univ _)
  simp [hB,hne]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
