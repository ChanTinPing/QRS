module

public import SATDotSchur2SparseScalar
@[expose] public section

namespace Response.SATSign.DotSparse2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_16 : Cell 16 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_17 : Cell 17 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_18 : Cell 18 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_19 : Cell 19 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_20 : Cell 20 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_21 : Cell 21 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_22 : Cell 22 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_23 : Cell 23 := by unfold Cell; decide +kernel

theorem cellBlock02 (i : ℕ) (lo : 16 ≤ i) (hi : i < 24) : Cell i := by
  have cases : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_16
  · exact cell_17
  · exact cell_18
  · exact cell_19
  · exact cell_20
  · exact cell_21
  · exact cell_22
  · exact cell_23

#print axioms cellBlock02
end Response.SATSign.DotSparse2
