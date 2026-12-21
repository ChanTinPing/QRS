module

public import Response.SAT.GPhysical
public import Response.SAT.GTwice
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Reflection
open ER (Law UnitInterval)
variable {ρ : Law} {ν A : ChannelLaw}

def invoice (o : Bool) (z : Twins Batch) :=
  billAt z.1.1.1 z.1.1.2 (o,z.1.2) z.2.1 z.2.2

theorem blank {p : Node} (h : ok p) : Green.kernel 1 p.2 = 0 := by
  simp [Green.kernel, min_eq_left (sub_nonneg.mpr h.1.2)]

set_option maxHeartbeats 1300000 in
theorem invoice_eq (o : Bool) (z : Twins Batch) (hx : ok z.1.1.1) (hy : ok z.1.1.2) :
    redo (physical o) (dup z) = invoice o z := by
  obtain ⟨hu,hv,ha⟩ := atNode_eq hx
  obtain ⟨hu',hv',ha'⟩ := atNode_eq hy
  simp only [redo,branchAt,dup,physical,mark,Green.amount,Green.density,pairWith,
    avoid,stay,End.off,fullValue,zero_mul,sub_zero,one_mul,blank hx,blank hy,
    mul_zero,zero_div,zero_add,invoice,billAt,raw,pre,post,hu,hv,ha,hu',hv',ha',mass]
  ring

theorem invoice_law {σ : Law} (ha : Calibrated σ A) (hs : safe σ)
    (hr : Regular ρ) (hn : Calibrated ρ ν) (o : Bool) :
    Integrable (invoice o) (siblings (gather ν A) ρ) ∧
    (∫ z, invoice o z ∂siblings (gather ν A) ρ) = charge o A (hit (End.full ρ) ν) := by
  obtain ⟨hi,he⟩ := physical_law ha hs hr hn o
  obtain ⟨hh,hj⟩ := twice ρ (physical_meas o) hi
  have hp : ∀ᵐ z ∂gather ν A, ok z.1.1 ∧ ok z.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((Measure.quasiMeasurePreserving_fst.ae (ok_ae hr hn)).and
        (Measure.quasiMeasurePreserving_snd.ae (ok_ae hr hn)))
  have ht : (fun z => redo (physical o) (dup z)) =ᵐ[siblings (gather ν A) ρ] invoice o :=
    (Measure.quasiMeasurePreserving_fst.ae hp).mono fun z hz => invoice_eq o z hz.1 hz.2
  exact ⟨hh.congr ht,(integral_congr_ae ht).symm.trans (hj.trans he)⟩
end Response.SAT.Frame
#print axioms Response.SAT.Frame.invoice_law