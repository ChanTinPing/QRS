module

public import SATNullFiniteMoments
@[expose] public section

/-! Literal integer harmonic rows for counts 3 through 1200. -/

namespace Response.SATSign
open Finset

private def nullAtoms : List (ℤ × ℤ) :=
  [(20,83480),(240,751508),(420,6406306),(680,6390002),(780,1360308),(850,866664),
    (890,4672926),(930,2097009),(990,2872461),(995,208205),(1000,1411201)]

def nullSpectralAtoms : List (ℤ × ℤ) := nullAtoms

def nullL2Units (N : ℕ) : ℤ :=
  (nullAtoms.map fun p => (100*p.2*p.1^(N-2))/(1000^(N-2))).sum

def nullL3Units (N : ℕ) : ℤ :=
  690000000+1090000000*94^(N-3)/100^(N-3)+620000000*52^(N-3)/100^(N-3)

def nullFiniteWeight (N t : ℕ) : ℤ :=
  let n := nullPriorCapUnits N
  let m := max n (nullMixedCapUnits N t)
  max (nullWeightUnits n n) (nullWeightUnits m n)

def nullRatioUnits (N t : ℕ) : ℤ :=
  let c := nullFiniteWeight N t
  ceilDiv ((c-nullL2Units N)*nullVarianceScale) (nullL3Units N-c)

def nullFiniteBill (N : ℕ) : ℤ :=
  ∑ t∈range (N-1), ((N-t:ℕ):ℤ)*((N-t-1:ℕ):ℤ)*nullRatioUnits N t

def nullFiniteRowOK (N : ℕ) : Bool :=
  (List.range (N-1)).all (fun t => decide (nullFiniteWeight N t < nullL3Units N)) &&
    decide (nullFiniteBill N < 0)

/-- Interpret a checked signed harmonic row, including its denominator checks. -/
theorem nullFiniteRow_sound {N : ℕ} (h : nullFiniteRowOK N = true) :
    (∀ t∈range (N-1), nullFiniteWeight N t < nullL3Units N) ∧ nullFiniteBill N < 0 := by
  unfold nullFiniteRowOK at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun t ht=>?_, of_decide_eq_true h.2⟩
  exact of_decide_eq_true (List.all_eq_true.mp h.1 t (List.mem_range.mpr (mem_range.mp ht)))

end Response.SATSign
