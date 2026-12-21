module

public import BookPrivateCavitySameMStaticTrueDegreeGateProjectPositive
public import BookPrivateCavitySameMStaticTrueDegreeGateMarkedClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_project_marked_integral (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (s h H : ℝ) :
    let G := degreeGateDirectRoster T d e p
    let P := degreeGateMixedSelected G m n
    let Ppos := degreeGatePositiveSelected G m n
    let V := degreeGateVisitWords G e m n
    let L (x : ↥P→ℝ) := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
    let Lpos (x : ↥Ppos→ℝ) := degreeGateRestrictedTapeExtend (Subtype.val : ↥Ppos→DegreeGateWordOffer) x
    let A := {x | DegreeGatePositiveSpine (L x) s m.1 ∧ DegreeGatePositiveSpine (L x) s n.1}
    let Apos := {x | DegreeGatePositiveSpine (Lpos x) s m.1 ∧ DegreeGatePositiveSpine (Lpos x) s n.1}
    (∫⁻ y in A, ENNReal.ofReal (H^V.card *
        (degreeGateModelQ h s * ∏ q∈Ppos,(degreeGateModelQ h (L y q))^2))
        ∂(Measure.pi fun z : ↥P=>degreeGateMarkedClock τ a m n z.1)) ≤
      (∫⁻ y in Apos, ENNReal.ofReal (H^V.card *
        (degreeGateModelQ h s * ∏ q : ↥Ppos,(degreeGateModelQ h (y q))^2))
        ∂(Measure.pi fun _ : ↥Ppos=>clockMeasure)) := by
  intro G P Ppos V L Lpos A Apos
  have hPP : Ppos⊆P := by
    intro q hq
    obtain ⟨hg,hs⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hg,hs.imp Or.inr Or.inr⟩
  let g (x : ↥Ppos) : ↥P := ⟨x.1,hPP x.2⟩
  let F (x : ↥P→ℝ) (q : ↥Ppos) := x (g q)
  have hg : Function.Injective g := by
    intro x z h'
    have h' := congrArg (Subtype.val : ↥P→DegreeGateWordOffer) h'
    exact Subtype.ext h'
  have hF := degree_gate_subtape_preserving g hg (fun (q : ↥P)=>degreeGateMarkedClock τ a m n q.1)
  have hLp (q : DegreeGateWordOffer) : Measurable (fun x=>Lpos x q) :=
    degree_gate_restricted_tape_measurable (Subtype.val : ↥Ppos→DegreeGateWordOffer) q
  have hAp : MeasurableSet Apos :=
    (degree_gate_positive_spine_measurable Lpos (fun _=>s) m.1 hLp measurable_const).inter
      (degree_gate_positive_spine_measurable Lpos (fun _=>s) n.1 hLp measurable_const)
  have hLq (x : ↥P→ℝ) (q : ↥Ppos) : L x q.1=F x q := by
    change degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x (g q).1=x (g q)
    exact Subtype.val_injective.extend_apply _ _ _
  have hLpQ (x : ↥Ppos→ℝ) (q : ↥Ppos) : Lpos x q.1=x q :=
    Subtype.val_injective.extend_apply _ _ _
  have hEq (x : ↥P→ℝ) (q : DegreeGateWordOffer)
      (h : DegreeGateStrictCone q m.1 ∨ DegreeGateStrictCone q n.1) :
      L x q=Lpos (F x) q := by
    have hmem : q∈Ppos := mem_filter.mpr ⟨
      h.elim (degree_gate_roster_ancestral T d e p m q hm) (degree_gate_roster_ancestral T d e p n q hn),h⟩
    exact (hLq x ⟨q,hmem⟩).trans (hLpQ (F x) ⟨q,hmem⟩).symm
  have hPre : F ⁻¹' Apos = A := by
    ext x
    change (DegreeGatePositiveSpine (Lpos (F x)) s m.1 ∧ DegreeGatePositiveSpine (Lpos (F x)) s n.1) ↔ _
    exact (and_congr (degree_gate_positive_spine_congr (L x) (Lpos (F x)) s m.1
      (fun q h=>hEq x q (Or.inl h))) (degree_gate_positive_spine_congr (L x) (Lpos (F x)) s n.1
      (fun q h=>hEq x q (Or.inr h)))).symm
  let w (x : ↥Ppos→ℝ) := ENNReal.ofReal
    (H^V.card*(degreeGateModelQ h s*(∏ q : ↥Ppos,(degreeGateModelQ h (x q))^2)))
  have hw : Measurable w := by
    unfold w degreeGateModelQ
    exact ((Finset.measurable_prod _ (fun q _=>by fun_prop)).const_mul _ |>.const_mul _).ennreal_ofReal
  have hW (x : ↥P→ℝ) : ENNReal.ofReal (H^V.card *
      (degreeGateModelQ h s * ∏ q∈Ppos,(degreeGateModelQ h (L x q))^2))=w (F x) := by
    change _=ENNReal.ofReal (H^V.card *
      (degreeGateModelQ h s * ∏ q∈Ppos.attach,(degreeGateModelQ h (F x q))^2))
    simp_rw [←hLq]
    exact congrArg (fun z=>ENNReal.ofReal (H^V.card*(degreeGateModelQ h s*z)))
      (Finset.prod_attach Ppos (fun q=>(degreeGateModelQ h (L x q))^2)).symm
  simp_rw [hW]
  rw [←hPre,hF.setLIntegral_comp_preimage hAp hw]
  apply degree_gate_positive_coordinate_remove_atoms
    (fun q : ↥Ppos=>degreeGateMarkWeight τ a m n q.1) (fun q=>degree_gate_mark_weight_le τ a m n q.1) Apos hAp
  intro x hx q
  obtain ⟨_,hPq⟩ := mem_filter.mp q.2
  rw [←hLpQ x q]
  exact hPq.elim (degree_gate_strict_spine_clock_pos (Lpos x) s m.1 q.1 hx.1)
    (degree_gate_strict_spine_clock_pos (Lpos x) s n.1 q.1 hx.2)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
