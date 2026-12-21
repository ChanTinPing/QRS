module

public import ERReportPrice
public import Response.SATGraph.OpenReport
@[expose] public section

/-! Identify the ideal half of the existing actual-vs-product joint
packet comparison with the measured single-star update, including zero
mass and all possible slot numberings. -/
open scoped Classical BigOperators BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [DecidableEq J]
  [Nonempty I] {h : ℕ} {i : J}
  (p : Probe.Law A) (rev : A → A) (sym : ∀ a, p.w (rev a) = p.w a)
  (π : Probe.Law (J → A)) (E : Fin h ≃ OtherPorts i)
  (P : I → Posterior A)

def openPacket : Packet A (J → A) h := ⟨π, fun w j => rev (w (E j).val)⟩

omit [Fintype I] [Nonempty I] in
include sym in
theorem openPacket_mono (w : J → A) (j : Fin h → I) :
    monoTest p.w (fun y => (P y).val) ((openPacket rev π E).request w) j =
      reportWord p rev w i (fun e => P (j (E.symm e))) := by
  unfold monoTest openPacket normalizer reportWord
  rw [← E.prod_comp]
  simp only [Equiv.symm_apply_apply, sym]
  rw [Finset.prod_div_distrib, div_eq_mul_inv, mul_comm]

variable (f : UnitTest A) (F : (A → ℝ) →ᵇ ℝ) (hF : ∀ x, F x = f.val x)

omit [Fintype I] [Nonempty I] in
include sym hF in
theorem openPacket_project (j : Fin h → I) :
    f.project π (fun w => w i)
      (fun w => monoTest p.w (fun y => (P y).val) ((openPacket rev π E).request w) j) =
      massTest (factoryRaw p rev π i) F (fun e => P (j (E.symm e))) := by
  let q := fun e => P (j (E.symm e))
  let L := fun w => reportWord p rev w i q
  have ea (a : A) : avg π (fun w => L w * (atom (w i)).w a) = factoryRaw p rev π i q a := by
    unfold avg factoryRaw
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w i = a
    · simp [atom,hw,L,mul_comm]
    · simp [atom,hw,L]
  have ez : avg π L = ∑ a, factoryRaw p rev π i q a := by
    rw [← show (∑ a, avg π (fun w => L w * (atom (w i)).w a)) =
      ∑ a, factoryRaw p rev π i q a from Finset.sum_congr rfl (fun a _ => ea a)]
    rw [← Probe.avg_sum]
    apply congrArg (avg π)
    funext w
    rw [← Finset.mul_sum, (atom (w i)).total, mul_one]
  simp_rw [openPacket_mono p rev sym π E P]
  change f.project π (fun w => w i) L = massTest (factoryRaw p rev π i) F q
  unfold UnitTest.project massTest
  rw [hF,ez]
  congr 2
  funext a
  rw [ea]

include sym hF in
/-- The already proved **joint** likelihood approximation for one open
packet may be used with this exact ideal right-hand model. No assumption
about an individual observation's probability enters this identity. -/
theorem openPacket_predict_as_update {pAddr : Probe.Law I} (hu : pAddr = uniform I)
    (C : Centered pAddr p) (eP : P = fun y => ⟨(C.row y).w,(C.row y).nonneg,(C.row y).total⟩) :
    (openPacket rev π E).predict (fun w => w i) f p.w (fun a => (P a).val) =
      ∫ x, massTest (factoryRaw p rev π i) F x
        ∂(ProbabilityMeasure.pi (fun _ : OtherPorts i => centeredChannel C)).val := by
  subst pAddr
  subst P
  unfold Packet.predict
  change _ = ∫ x, massTest (factoryRaw p rev π i) F x ∂Measure.pi (fun _ : OtherPorts i =>
    atoms (uniform I) (fun y => (⟨(C.row y).w,(C.row y).nonneg,(C.row y).total⟩ : Posterior A)))
  rw [pi_atoms, atoms_read]
  let equiv : (Fin h → I) ≃ (OtherPorts i → I) := E.arrowCongr (Equiv.refl I)
  have hz (j : Fin h → I) :
      (iid (uniform I) (OtherPorts i)).w (equiv j) = (uniform (Fin h → I)).w j := by
    unfold iid uniform
    dsimp only
    rw [← E.prod_comp]
    simp
  unfold avg
  refine Fintype.sum_equiv equiv _ _ (fun j => ?_)
  rw [hz]
  apply congrArg (fun x : ℝ => (uniform (Fin h → I)).w j * x)
  exact openPacket_project p rev sym π E _ f F hF j



end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.openPacket_predict_as_update
