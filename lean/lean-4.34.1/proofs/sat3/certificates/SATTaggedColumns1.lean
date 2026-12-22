module

public import SATTaggedProfile1
@[expose] public section
namespace Response.SATSign.Tagged.Packing.Profile1
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
theorem packed_one : cols.one = pack 144 (fun _ => 1) 1025 := by
  decide +kernel
#print axioms packed_one
theorem packed_lin : cols.lin = pack 144 id 1025 := by
  decide +kernel
#print axioms packed_lin
theorem packed_quad : cols.quad = pack 144 (fun k => k*k) 1025 := by
  decide +kernel
#print axioms packed_quad
theorem packed_left : cols.left = pack 144 (col false 1024 A) 1025 := by
  decide +kernel
#print axioms packed_left
theorem packed_middle : cols.middle = pack 144 (col false 1024 B) 1025 := by
  decide +kernel
#print axioms packed_middle
theorem packed_right : cols.right = pack 144 (col true 1024 C) 1025 := by
  decide +kernel
#print axioms packed_right

theorem assembled_cols : cols = assembled A B C 1024 144 :=
  by
    unfold assembled arrays
    rw [← packed_one,← packed_lin,← packed_quad,← packed_left,← packed_middle,← packed_right]

#print axioms assembled_cols
end Response.SATSign.Tagged.Packing.Profile1
