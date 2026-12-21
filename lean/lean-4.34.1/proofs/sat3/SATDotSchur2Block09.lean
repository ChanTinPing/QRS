module

public import SATDotSchur2SparseScalar
@[expose] public section

namespace Response.SATSign.DotSparse2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_72 : Cell 72 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_73 : Cell 73 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_74 : Cell 74 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_75 : Cell 75 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_76 : Cell 76 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_77 : Cell 77 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_78 : Cell 78 := by unfold Cell; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cell_79 : Cell 79 := by unfold Cell; decide +kernel

theorem cellBlock09 (i : ℕ) (lo : 72 ≤ i) (hi : i < 80) : Cell i := by
  have cases : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_72
  · exact cell_73
  · exact cell_74
  · exact cell_75
  · exact cell_76
  · exact cell_77
  · exact cell_78
  · exact cell_79

#print axioms cellBlock09
end Response.SATSign.DotSparse2
