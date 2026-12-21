module

public import SATDotRayTax
@[expose] public section
open Response.SATSign.Middle.NorthFinite
open Response.SATSign.Middle.NorthFinite.Atom
open Response.SATSign.Middle.NorthFinite.Atom.Markov
open Response.SATSign.Middle.NorthFinite.Pack
open Response.SATSign.Middle.NorthFinite.Pack.Batch

namespace NorthCert.Kernel
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 2400

def diagCell (Z : MomTab) (c i z : ℕ) : Bool :=
  let s := i/26
  let t := i%26
  cell s t (coeff 2 s s) (coeff 0 t t) (Z (s+t) (s+t))
    (signedRow z i - tax c s t)

theorem diagonal_upper (M : ℕ → ℕ → ℕ → ℝ) (Z : MomTab)
    {xs : List ℕ}
    (hspec : ZSpec M Z)
    (hcheck : allRows (diagCell Z (∑ i, PackBill.packet i)) 0 xs)
    (hlen : xs.length = 2496) :
    ∀ i : RayIndex, scaleEta *
       (kernelRead M (rayS i) (rayT i) (rayS i) (rayT i) + (toll i + 0.00030)) ≤
       decodeZ rayY (matrix xs i i)*weight (rayS i) := by
  intro i
  have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
  have h := allRows_get hcheck i.val hi
  rw [zero_add] at h
  have hs : rayS i < 96 := by unfold rayS; omega
  have ht : rayT i < 26 := by unfold rayT; omega
  obtain ⟨F,hF,hf,hm⟩ := hspec (rayS i + rayT i) (rayS i + rayT i) (by omega) (by omega)
  change cell (rayS i) (rayT i) (coeff 2 (rayS i) (rayS i))
    (coeff 0 (rayT i) (rayT i)) (Z (rayS i+rayT i) (rayS i+rayT i))
    (signedRow xs[i.val] i.val - tax (∑ j, PackBill.packet j) (rayS i) (rayT i)) at h
  rw [coeff_eq,coeff_eq,hF] at h
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at h
  have hr := read_compare M (rayS i) (rayT i) (rayS i) (rayT i)
    F (by omega) h.1 hf hm _ h.2
  have ht' := tax_ok i
  rw [matrix,List.getElem?_eq_getElem hi,Option.getD_some,mul_add]
  refine le_trans (add_le_add hr ht') ?_
  unfold decodeZ
  rw [Int.cast_sub,sub_div,sub_mul,sub_add_cancel]

#print axioms diagonal_upper
end NorthCert.Kernel
