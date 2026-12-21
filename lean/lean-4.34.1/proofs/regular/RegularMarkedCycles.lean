module

public import RegularMarkedLimit
public import RegularOrdinary
@[expose] public section

/-! A common cycle family for both marked laws. The index is the length
minus one. Different marks may have the same index. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

def rings (n d : ℕ) : ℕ → Finset (Pins (socket n d))
  | 0 => shortPins n d 0
  | 1 => shortPins n d 1
  | i+2 => longPins n d i

theorem rings_circuit {n d : ℕ} (i : ℕ) (P : Pins (socket n d)) (h : P ∈ rings n d i) :
    Circuit P ∧ P.card = i+1 := by
  match i with
  | 0 => exact short_circuit 0 P h
  | 1 => exact short_circuit 1 P h
  | i+2 => exact ⟨long_circuit i P h,long_size i P h⟩

theorem rings_count {n : ℕ} (d i : ℕ) (s : Finset (Fin n)) :
    (((rings n d i).filter fun P => Disjoint (vertices P) s).card : ℝ) =
      fresh (i+1) (n-s.card) * ((d:ℝ)^(i+1) * cycleRate ((d:ℝ)-1) i) := by
  match i with
  | 0 => exact short_avoiding 0 s
  | 1 => exact short_avoiding 1 s
  | i+2 => exact long_count d i s

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] (E : Ensemble)
    (len : I → ℕ) (H : (n : ℕ) → Test I (E.Sample n) n d) (a : I → ℝ)

def cycleLocal : Prop :=
  Local (fun n i => rings n d (len i)) (fun i => len i+1) H E.weight
    (fun i => a i / (d:ℝ)^(len i+1))

theorem cycle_factorial (hd : 0 < d) (locality : cycleLocal E len H a)
    (ex : ∀ᶠ n in admissible d, Exclusive (fun i => rings n d (len i)) (H n)) :
    FactorialLimits E.weight (fun n => number (fun i => rings n d (len i)) (H n))
      (fun i => cycleRate ((d:ℝ)-1) (len i) * a i) (admissible d) := by
  have he (i : I) : (d:ℝ)^(len i+1) * cycleRate ((d:ℝ)-1) (len i) *
      (a i / (d:ℝ)^(len i+1)) = cycleRate ((d:ℝ)-1) (len i) * a i := by
    have : 0 < (d:ℝ) := by exact_mod_cast hd
    field_simp
  have h := factorial (fun n i => rings n d (len i)) (fun i => len i+1)
    (fun i => cycleRate ((d:ℝ)-1) (len i)) H E.weight _
    (fun _ => Nat.succ_pos _) (fun _ i => rings_circuit (len i))
    (fun _ i => rings_count d (len i)) E.nonneg ex locality
  simpa only [he] using h

end Marked
#print axioms Marked.cycle_factorial
end Response.Regular.PairingLimit
