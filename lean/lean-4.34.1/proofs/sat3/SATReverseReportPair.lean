module

public import SATReverseRowPeak
public import SATEnergyHalves
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

/-- Unpack the other literal reports in their actual relative order. -/
def unpack (d : ℕ) (i : Fin 3) : Screen d i ≃ᵐ (Output d × Output d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : OtherSlots i=>Output d) (finSuccAboveEquiv i)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _=>Output d))

theorem unpack_law (i : Fin 3) (K : OtherSlots i → ProbabilityMeasure (Output d)) :
    MeasurePreserving (unpack d i)
      (Measure.pi fun j=>(K j : Measure (Output d)))
      ((K (finSuccAboveEquiv i 0) : Measure (Output d)).prod
        (K (finSuccAboveEquiv i 1) : Measure (Output d))) := by
  have h := (measurePreserving_piCongrLeft (fun j=>(K j : Measure (Output d)))
    (finSuccAboveEquiv i)).symm
  exact (measurePreserving_piFinTwo (fun j=>(K (finSuccAboveEquiv i j) : Measure (Output d)))).comp h

def decodedSign (q : Output d) : Bool :=
  decide (∃ a : Letter d,a.1 = true ∧ Reveal.gives a q)

theorem decodedSign_meas (d : ℕ) : Measurable (decodedSign (d:=d)) := by
  have he : MeasurableSet {q : Output d | ∃ a : Letter d,a.1 = true ∧ Reveal.gives a q} := by
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun a=>?_
    by_cases h : a.1=true
    · simp only [h,true_and];exact Reveal.gives_meas a
    · simp [h]
  have hx : decodedSign (d:=d) = fun q=>if ∃ a : Letter d,a.1=true ∧ Reveal.gives a q then true else false := by
    funext q
    unfold decodedSign
    split
    · exact decide_eq_true ‹_›
    · exact decide_eq_false ‹_›
  rw [hx]
  exact Measurable.ite he measurable_const measurable_const

theorem sign_decision {A : Type} (bit : A → Bool) (p : A → Prop) (a : A)
    (ha : p a) (hs : ∀ b,p b → bit a = bit b) :
    decide (∃ b, bit b = true ∧ p b) = bit a := by
  cases hA : bit a
  · exact decide_eq_false fun ⟨b,hb,hg⟩=>Bool.false_ne_true (hA.symm.trans ((hs b hg).trans hb))
  · exact decide_eq_true ⟨a,hA,ha⟩

theorem sign_decision_ae {A Q : Type} [Countable A] [MeasurableSpace Q] {μ : Measure Q}
    (bit : A → Bool) (p : A → Q → Prop) (a : A) (R : A → A → Prop)
    (hr : ∀ b,R a b → bit a = bit b)
    (ha : ∀ᵐ q ∂μ,p a q) (hs : ∀ b,∀ᵐ q ∂μ,p b q → R a b) :
    ∀ᵐ q ∂μ, decide (∃ b, bit b = true ∧ p b q) = bit a := by
  filter_upwards [ae_all_iff.mpr hs,ha] with q hq hp
  exact sign_decision bit (fun b=>p b q) a hp (fun b hb=>hr b (hq b hb))

theorem sign_knows (h : Reveal.Knows Γ false (Reveal.Veq 0)) {a : Letter d} (ha : signedActualEdgeLaw d {a} ≠ 0) :
    ∀ᵐ q ∂posteriorPortTilt (Γ false : Measure _) a, decodedSign q = a.1 := by
  exact sign_decision_ae (A:=Reveal.L d) (Q:=Reveal.Q d)
    (μ:=posteriorPortTilt (Γ false : Measure (Reveal.Q d)) a) (fun b : Letter d=>b.1) (Reveal.gives (d:=d)) a (Reveal.Veq (d:=d) 0) (fun _ h'=>h'.1)
    (Reveal.own_support (d:=d) (Γ false : Measure (Reveal.Q d)) a) (h a ha)

theorem decodedSign_correct (h : CountableBayes d Γ) {a : Letter d} (ha : Live a) :
    ∀ᵐ q ∂(h.fixed.reply false a : Measure (Output d)), decodedSign q = a.1 := by
  rw [h.fixed.reply_live _ ha]
  exact sign_knows (Reveal.first_variable h) ha.edgeLaw

#print axioms unpack_law
#print axioms decodedSign_correct
end Response.SATModel.ReverseReport.Cavity
