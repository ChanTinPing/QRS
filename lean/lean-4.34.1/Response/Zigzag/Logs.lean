module

public import Response.Zigzag.Partition
public import Response.Zigzag.Deficit
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
open Palm
variable {I Ω : Type} [Fintype I] [Fintype Ω] {P : Palm I Ω} {w : Finset I → ℝ}

theorem Packing.ratio (h : Packing P w) (A B : Finset I) :
    exp (value w A - value w B) = partition w A / partition w B := by
  rw [value,value,exp_sub,exp_log (h.positive _),exp_log (h.positive _)]

theorem Packing.deficit (h : Packing P w) {i j : I} (hne : j ≠ i)
    (ha : P.adj i j) {A : Finset I} (hi : i ∉ A) (hj : j ∉ A) :
    0 ≤ inc (value w) i A - inc (value w) i (insert j A) ∧
    inc (value w) i A - inc (value w) i (insert j A) ≤
      inc (value w) i A * inc (value w) j A := by
  let a := inc (value w) i A
  let b := inc (value w) j A
  let c := value w (insert i (insert j A)) - value w A
  have he : exp c = exp a + exp b - 1 := by
    simp only [a,b,c,inc,h.ratio]
    have hp := h.positive A
    field_simp
    linarith [h.disjoint_sum hne ha hi hj]
  have hu := Zigzag.deficit (show 0 ≤ a from sub_nonneg.mpr (h.increasing (subset_insert _ _)))
    (show 0 ≤ b from sub_nonneg.mpr (h.increasing (subset_insert _ _))) he
  suffices hh : inc (value w) i A - inc (value w) i (insert j A) = a+b-c by
    rw [hh]; exact hu
  unfold a b c inc
  ring

theorem Packing.bound (h : Packing P w) (s : Finset I) :
    P.Bound s (fun _ _ => 0) (value w) := by
  intro i _ j _ hn ha A hi hj
  linarith [(h.deficit hn ha hi hj).1]
end Response.Zigzag
