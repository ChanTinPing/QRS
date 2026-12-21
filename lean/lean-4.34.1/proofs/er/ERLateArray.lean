module

public import ERStageArray
public import ERFixedBlock
@[expose] public section

/-! A reserve larger than the actual hole count may be used for
selecting the first comparison. This allows a late start in the array. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ} (P : Stages X b h)
    (f : Pins X b h)

theorem allowance_le {u s n : ℕ} (hb : 0 < b) (hu : h ≤ u) (hs : s = start b u)
    (le : s ≤ n) :
    allowance (b:=b) (h:=h) s (n-s) ≤
      (2*u+6*b:ℝ) * (1+2*log (2*(n*b:ℕ)+1:ℝ)) := by
  let L := log (2*(n*b:ℕ)+1:ℝ)
  have hl : 0 ≤ L := log_nonneg (le_add_of_nonneg_left (by positivity))
  obtain ⟨floor,ceiling⟩ := start_bounds (h:=u) hb
  rw [← hs] at floor ceiling
  have cmp : log (2*(s*b:ℕ):ℝ) ≤ L := by
    have sp : 0 < s*b := by omega
    have l := Nat.mul_le_mul_right b le
    exact log_le_log (by positivity) (by exact_mod_cast (show 2*(s*b) ≤ 2*(n*b)+1 by omega))
  have a : (2*(s*b:ℕ):ℝ)*log (2*(s*b:ℕ):ℝ) ≤ (2*u+6*b:ℝ)*L := by
    refine (mul_le_mul_of_nonneg_left cmp (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hl)
    exact_mod_cast (show 2*(s*b) ≤ 2*u+6*b by omega)
  have t : log ((n-s:ℕ):ℝ) ≤ L := by
    by_cases z : n-s = 0
    · simpa only [z,Nat.cast_zero, log_zero] using hl
    have g : n ≤ n*b := Nat.le_mul_of_pos_right _ hb
    exact log_le_log (by positivity) (by exact_mod_cast (show n-s ≤ 2*(n*b)+1 by omega))
  have c : (2*h+4*b:ℝ) * (1+log ((n-s:ℕ):ℝ)) ≤ (2*u+6*b:ℝ) * (1+L) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl t) (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (show 2*h+4*b ≤ 2*u+6*b by omega)
  unfold allowance
  unfold L at *
  linarith only [a,c]

def Paid (u n : ℕ) (r c : ℝ) :=
  ∃ T : ℕ, 0 < T ∧
    (∀ t ∈ range T, log (Fintype.card (f.Y n t):ℝ) ≤ c) ∧
    ∀ j, start b u ≤ j → j < n →
      (∑ t ∈ range T, pinnedIncrement μ P f j t) ≤ T*r

theorem paid_cost {u n : ℕ} {r c : ℝ} (hb : 0 < b) (hu : h ≤ u) (hr : 0 ≤ r)
    (le : start b u ≤ n) (paid : Paid μ P f u n r c) :
    cost μ P n ≤ n*r+c + (2*u+6*b:ℝ) * (1+2*log (2*(n*b:ℕ)+1:ℝ)) := by
  let s := start b u
  have floor := (start_bounds (h:=u) hb).1
  obtain ⟨T,ht,pins,pay⟩ := paid
  have eq : s+(n-s)=n := Nat.add_sub_of_le le
  have bound := array_cost μ P f s (n-s) T hb (by unfold s; omega) ht
    (by rw [eq]; exact pins) (r:=r) (fun j hj => pay (s+j) (Nat.le_add_right _ _)
      (by have := mem_range.mp hj; omega))
  rw [eq] at bound
  exact bound.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hr) le_rfl)
    (allowance_le hb hu rfl le))

#print axioms paid_cost
end Response.ERLower.Macro
