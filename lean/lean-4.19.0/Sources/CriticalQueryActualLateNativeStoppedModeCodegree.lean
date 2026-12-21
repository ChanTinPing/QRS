module

public import CriticalQueryActualLateNativeStoppedPhysicalMode
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM
open scoped Topology
noncomputable section

theorem native_fifo_host_gate_cap_mono {n B C : ℕ} (z : OriginalRank n) (hBC : B≤C)
    (hB : nativeFIFOHostBad n B z=false) : nativeFIFOHostBad n C z=false := by
  obtain ⟨hD,hS,hB'⟩ := native_fifo_host_gate_extract z hB
  have hCap : nativeFIFOCodegreeBad n C z=false := by
    cases he : nativeFIFOCodegreeBad n C z
    · rfl
    · obtain ⟨u,v,huv⟩ := (t4ClassicalBit_iff _).mp he
      exact (not_lt_of_ge ((hB' u v).trans (Nat.cast_le.mpr hBC)) huv).elim
  simp [nativeFIFOHostBad,hD,hS,hCap]

theorem native_fifo_cap_exponent_mono (n : ℕ) (hn : 1≤n) {b c : ℝ} (hbc : b≤c) :
    nativeFIFOCap n b≤nativeFIFOCap n c := by
  apply Nat.ceil_mono
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hn
  · exact hbc

theorem native_fifo_host_gate_exponent_mono {n : ℕ} (hn : 1≤n)
    (z : OriginalRank n) {b c : ℝ} (hbc : b≤c)
    (hB : nativeFIFOHostBad n (nativeFIFOCap n b) z=false) :
    nativeFIFOHostBad n (nativeFIFOCap n c) z=false :=
  native_fifo_host_gate_cap_mono z (native_fifo_cap_exponent_mono n hn hbc) hB

#print axioms native_fifo_host_gate_exponent_mono
end
end JSP960.CriticalQuery.FixedSample
