module

public import SATDotSchur2SparseScalar
@[expose] public section

namespace Response.SATSign.DotSparse2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_40 : Cell 40 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_41 : Cell 41 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_42 : Cell 42 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_43 : Cell 43 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_44 : Cell 44 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_45 : Cell 45 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_46 : Cell 46 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_47 : Cell 47 := by unfold Cell; decide +kernel

theorem cellBlock05 (i : ℕ) (lo : 40 ≤ i) (hi : i < 48) : Cell i := by
  have cases : i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_40
  · exact cell_41
  · exact cell_42
  · exact cell_43
  · exact cell_44
  · exact cell_45
  · exact cell_46
  · exact cell_47

#print axioms cellBlock05
end Response.SATSign.DotSparse2
