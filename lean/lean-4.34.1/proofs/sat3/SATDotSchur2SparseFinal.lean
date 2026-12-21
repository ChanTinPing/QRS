module

public import SATDotSchur2SparseLink
public import SATDotSchur2Grid
public import SATSchurRow2_0
public import SATDotSchur2ChunkRow2
public import SATDotSchur2ChunkRow3
public import SATDotSchur2ChunkRow5
public import SATDotSchur2ChunkRow6
public import SATDotSchur2ChunkRow8
public import SATDotSchur2ChunkRow11
public import SATDotSchur2ChunkRow13
public import SATDotSchur2_15
public import SATDotSchur2_16
public import SATDotSchur2_18
public import SATDotSchur2_20
public import SATDotSchur2_22
public import SATDotSchur2_25
public import SATDotSchur2_29
public import SATDotSchur2_37
public import SATDotSchur2_46
@[expose] public section

namespace Response.SATSign.DotSparse2

theorem actual_checks : Checks := by
  intro i hi
  simp only [active, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3,27,32,nullSchurRow2_0⟩
  · exact ⟨2,27,32,nullSchurDotChunkRow2_2⟩
  · exact ⟨2,27,32,nullSchurDotChunkRow2_3⟩
  · exact ⟨2,27,32,nullSchurDotChunkRow2_5⟩
  · exact ⟨2,27,32,nullSchurDotChunkRow2_6⟩
  · exact ⟨2,27,32,nullSchurDotChunkRow2_8⟩
  · exact ⟨3,27,32,nullSchurDotChunkRow2_11⟩
  · exact ⟨3,27,32,nullSchurDotChunkRow2_13⟩
  · exact ⟨5,27,32,nullSchurDotRow2_15⟩
  · exact ⟨5,27,32,nullSchurDotRow2_16⟩
  · exact ⟨7,27,32,nullSchurDotRow2_18⟩
  · exact ⟨7,27,32,nullSchurDotRow2_20⟩
  · exact ⟨7,27,32,nullSchurDotRow2_22⟩
  · exact ⟨9,27,32,nullSchurDotRow2_25⟩
  · exact ⟨9,27,32,nullSchurDotRow2_29⟩
  · exact ⟨7,27,32,nullSchurDotRow2_37⟩
  · exact ⟨9,27,32,nullSchurDotRow2_46⟩

theorem actual_test : Middle.Test₂ := test_of_checks sparse_grid_checked actual_checks

#print axioms actual_checks
#print axioms actual_test
end Response.SATSign.DotSparse2
