module

public import SATNullFiniteRows
@[expose] public section

namespace Response.SATSign

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nullRowsSmall : ∀ i : Fin 62, nullFiniteRowOK (i.val+3) = true := by
  decide +kernel

theorem nullRowsSmall_checked {N : ℕ} (hN₀ : 3≤N) (hN₁ : N≤64) : nullFiniteRowOK N = true := by
  have h := nullRowsSmall ⟨N-3, by omega⟩
  change nullFiniteRowOK (N-3+3) = true at h
  rwa [Nat.sub_add_cancel hN₀] at h

end Response.SATSign
