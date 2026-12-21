module

public import ERWarningRead
public import ERWarningBound
@[expose] public section

/-! The exact two-letter distribution at any one port of the
conditioned star. The reversal exchanges the two scalar arguments. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} (hk : 2 ≤ k)

def compatible (x y : Option (Fin k)) : ℝ :=
  if ∃ a, x = some a ∧ y = some a then 0 else 1

def omega (s t : UnitInterval) (x y : Option (Fin k)) :=
  (theta hk s).w x * (theta hk t).w y * compatible x y / ER.q k s t

theorem omega_rev (s t : UnitInterval) (x y : Option (Fin k)) :
    omega hk s t x y = omega hk t s y x := by
  have eq : compatible x y = compatible y x := by simp [compatible,and_comm]
  unfold omega ER.q
  rw [eq,mul_comm (1-(s:ℝ)),mul_comm ((theta hk s).w _)]

theorem output_live (b : Fin (n+1)) (x y : Option (Fin k)) (w : Word k n) :
    ER.live (physicalMissing (put b y w)) * (if outgoing (put b y w) b = x then 1 else 0) =
      compatible x y * readLetter x (physicalMissing w) := by
  rw [missing_put]
  cases x with
  | some a =>
    simp only [outgoing_iff,without_put,readLetter,exactOne]
    by_cases h : physicalMissing w = {a}
    · cases y with
      | none => simp [h,eraseNamed,ER.live,compatible]
      | some c =>
        by_cases he : c = a
        · subst c; simp [h,eraseNamed,ER.live,compatible]
        · simp [h,eraseNamed,ER.live,compatible,he]
    simp [h]
  | none =>
    have blank : outgoing (put b y w) b = none ↔ (physicalMissing w).card ≠ 1 := by
      rw [Ne,card_eq_one]
      cases he : outgoing (put b y w) b with
      | none =>
        have bad (a : Fin k) : physicalMissing w ≠ {a} := by
          intro h
          have e := (outgoing_iff (put b y w) b a).mpr ((without_put b y w).trans h)
          rw [he] at e
          contradiction
        simp [bad]
      | some a =>
        have e := (without_put b y w).symm.trans ((outgoing_iff _ _ _).mp he)
        simp [e]
    have hcomp : compatible (none : Option (Fin k)) y = 1 := by simp [compatible]
    simp only [blank,hcomp,one_mul,readLetter,many]
    rcases (show (physicalMissing w).card = 0 ∨ (physicalMissing w).card = 1 ∨
      2 ≤ (physicalMissing w).card by omega) with hz|ho|hs
    · have h := card_eq_zero.mp hz
      cases y <;> simp [h,eraseNamed,ER.live]
    · simp [ho]
    have hpos : (eraseNamed y (physicalMissing w)).card ≠ 0 := by
      cases y with
      | none => simp only [eraseNamed]; omega
      | some a =>
        simp only [eraseNamed]
        by_cases h : a ∈ physicalMissing w
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
    simp [ER.live,hpos,hs,show (physicalMissing w).card ≠ 1 by omega]

theorem port_exact (u : Inputs (n+1)) (b : Fin (n+1)) (x y : Option (Fin k)) :
    avg (conditional hk u) (fun w => if outgoing w b = x ∧ w b = y then 1 else 0) =
      omega hk (message hk (tail b u)) (u b) x y := by
  let f (w : Word k (n+1)) := ER.live (physicalMissing w) *
    (if outgoing w b = x ∧ w b = y then (1:ℝ) else 0)
  have read : avg (conditional hk u) (fun w => if outgoing w b = x ∧ w b = y then 1 else 0) =
      avg (product hk u) f / ER.Z k (inputs u) := by
    simp only [conditional,avg,f,sum_div,div_mul_eq_mul_div,mul_assoc]
  rw [read,product_drop hk u b,avg,sum_eq_single y]
  · have eq (w : Word k n) : f (put b y w) = compatible x y * readLetter x (physicalMissing w) := by
      have atb : put b y w b = y := by simp [put]
      simp only [f,atb,and_true,output_live]
    simp only [eq,Probe.scale,read_cavity]
    rw [omega,socket_factor hk u b]
    have hp := z_pos hk (tail b u)
    have hq := q_pos hk (message hk (tail b u)) (u b)
    field_simp
  · intro a _ ne
    simp [f,put,ne]
  · simp

#print axioms port_exact
end Response.ERLower.WordKernel
