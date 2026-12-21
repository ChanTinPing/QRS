module

public import SATNullGroupedRows
@[expose] public section

/-! Kernel replay of the compressed harmonic rows for counts 65 through 1200. -/

namespace Response.SATSign

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem rows65 : ∀ i : Fin 128, nullGroupedRowOK (65+i.val)=true := by
  decide +kernel

private theorem rows193 : ∀ i : Fin 128, nullGroupedRowOK (193+i.val)=true := by
  decide +kernel

private theorem rows321 : ∀ i : Fin 128, nullGroupedRowOK (321+i.val)=true := by
  decide +kernel

private theorem rows449 : ∀ i : Fin 128, nullGroupedRowOK (449+i.val)=true := by
  decide +kernel

private theorem rows577 : ∀ i : Fin 128, nullGroupedRowOK (577+i.val)=true := by
  decide +kernel

private theorem rows705 : ∀ i : Fin 128, nullGroupedRowOK (705+i.val)=true := by
  decide +kernel

private theorem rows833 : ∀ i : Fin 128, nullGroupedRowOK (833+i.val)=true := by
  decide +kernel

private theorem rows961 : ∀ i : Fin 128, nullGroupedRowOK (961+i.val)=true := by
  decide +kernel

private theorem rows1089 : ∀ i : Fin 112, nullGroupedRowOK (1089+i.val)=true := by
  decide +kernel

private theorem checkBlock {a k N : ℕ} (h : ∀ i : Fin k, nullGroupedRowOK (a+i.val)=true)
    (ha : a≤N) (hN : N<a+k) : nullGroupedRowOK N=true := by
  have hh := h ⟨N-a, by omega⟩
  change nullGroupedRowOK (a+(N-a))=true at hh
  simpa only [Nat.add_sub_of_le ha] using hh

theorem nullGroupedRows_checked {N : ℕ} (h₀ : 65≤N) (h₁ : N≤1200) :
    nullGroupedRowOK N=true := by
  by_cases h : N<193
  · exact checkBlock rows65 h₀ (by omega)
  by_cases h' : N<321
  · exact checkBlock rows193 (by omega) (by omega)
  by_cases h'' : N<449
  · exact checkBlock rows321 (by omega) (by omega)
  by_cases h''' : N<577
  · exact checkBlock rows449 (by omega) (by omega)
  by_cases h₄ : N<705
  · exact checkBlock rows577 (by omega) (by omega)
  by_cases h₅ : N<833
  · exact checkBlock rows705 (by omega) (by omega)
  by_cases h₆ : N<961
  · exact checkBlock rows833 (by omega) (by omega)
  by_cases h₇ : N<1089
  · exact checkBlock rows961 (by omega) (by omega)
  exact checkBlock rows1089 (by omega) (by omega)

end Response.SATSign
