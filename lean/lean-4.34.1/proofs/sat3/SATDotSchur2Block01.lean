module

public import SATDotSchur2SparseScalar
@[expose] public section

namespace Response.SATSign.DotSparse2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_8 : Cell 8 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_9 : Cell 9 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_10 : Cell 10 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_11 : Cell 11 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_12 : Cell 12 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_13 : Cell 13 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_14 : Cell 14 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_15 : Cell 15 := by unfold Cell; decide +kernel

theorem cellBlock01 (i : ℕ) (lo : 8 ≤ i) (hi : i < 16) : Cell i := by
  have cases : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_8
  · exact cell_9
  · exact cell_10
  · exact cell_11
  · exact cell_12
  · exact cell_13
  · exact cell_14
  · exact cell_15

#print axioms cellBlock01
end Response.SATSign.DotSparse2
