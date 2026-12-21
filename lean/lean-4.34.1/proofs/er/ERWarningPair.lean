module

public import ERWarningRecord
@[expose] public section

/-! At an ordered pair of distinct sockets, a continuation contributes
only when both incoming letters are blank and two colours are missing.
The exterior contains neither of the selected sockets. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical

variable {k n : ℕ} {J : Type} (hk : 2 ≤ k)

theorem through_drop (w : Fin (n+1) → PortPool.Letter (Tag J k) k) (b : Fin (n+1)) (z : J) :
    through side (unitAt z) w b = ∑ c : Fin n,
      if (w (b.succAbove c)).incoming = none then unitAt z (side (w (b.succAbove c)).tag)
      else 0 := by
  let f := fun t => if (w t).incoming = none then unitAt z (side (w t).tag) else 0
  change (∑ t ∈ univ.erase b, f t) = ∑ c, f (b.succAbove c)
  apply add_left_cancel (a:=f b)
  rw [add_sum_erase _ _ (mem_univ b),Fin.sum_univ_succAbove _ b]

theorem pair_drop (inc out : Fin (n+2) → J) (b : Fin (n+2))
    (p q z : J) (x y : Fin k) (v : Word k (n+2)) :
    pairAt Prod.swap side (blanks p q) x y (unitAt z) (record inc out v) b ≤
      ∑ c : Fin (n+1), if inc b = p ∧ out b = q ∧ inc (b.succAbove c) = z then
        if v b = none ∧ v (b.succAbove c) = none ∧ x ∈ physicalMissing v ∧
          y ∈ physicalMissing v then (1:ℝ) else 0 else 0 := by
  rw [pairAt,record_remaining]
  split
  next h =>
    obtain ⟨hit,_,hx,hy⟩ := h
    simp only [record,blanks,Prod.swap,Prod.mk.injEq] at hit
    obtain ⟨⟨ho,_⟩,hi,he⟩ := hit
    rw [through_drop]
    refine sum_le_sum fun c _ => ?_
    by_cases hz : inc (b.succAbove c) = z <;> simp [record,unitAt,side,hz,ho,hi,he,hx,hy]
  exact sum_nonneg fun c _ => by split_ifs <;> norm_num

def pairPrice (u : Inputs (n+2)) (inc out : Fin (n+2) → J)
    (b : Fin (n+2)) (c : Fin (n+1)) (p q z : J) :=
  if inc b = p ∧ out b = q ∧ inc (b.succAbove c) = z then
    4*(u b).val*(u (b.succAbove c)).val *
      (avoiding k 2 (inputs (tail c (tail b u))) / ER.Z k (inputs (tail c (tail b u))))
  else 0

theorem marked_pair [Fintype J] (u : Inputs (n+2)) (inc out : Fin (n+2) → J)
    (b : Fin (n+2)) (p q z : J) (x y : Fin k) (ne : x ≠ y) :
    avg (marked hk u inc out) (fun w => pairAt Prod.swap side (blanks p q) x y (unitAt z) w b) ≤
      ∑ c, pairPrice (k:=k) u inc out b c p q z := by
  rw [marked,SATGraph.avg_push]
  refine (Probe.mono _ (pair_drop inc out b p q z x y)).trans ?_
  rw [avg_finset_sum']
  apply sum_le_sum
  intro c _
  by_cases h : inc b = p ∧ out b = q ∧ inc (b.succAbove c) = z
  · simp only [pairPrice,h]
    exact twoBlank_bound hk u b c x y ne
  simp [pairPrice,h]

#print axioms marked_pair
end Response.ERLower.WordKernel
