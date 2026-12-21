module

public import SATDotSchur2SparseScalar
@[expose] public section

namespace Response.SATSign.DotSparse2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_24 : Cell 24 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_25 : Cell 25 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_26 : Cell 26 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_27 : Cell 27 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_28 : Cell 28 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_29 : Cell 29 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_30 : Cell 30 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_31 : Cell 31 := by unfold Cell; decide +kernel

theorem cellBlock03 (i : ℕ) (lo : 24 ≤ i) (hi : i < 32) : Cell i := by
  have cases : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_24
  · exact cell_25
  · exact cell_26
  · exact cell_27
  · exact cell_28
  · exact cell_29
  · exact cell_30
  · exact cell_31

#print axioms cellBlock03
end Response.SATSign.DotSparse2
