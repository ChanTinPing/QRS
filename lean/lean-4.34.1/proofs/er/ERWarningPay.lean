module

public import ERWarningTilt
@[expose] public section

/-! The selected incoming parent is independent of every child
price. Its complete factor is its single-sided blank mass. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} {J : Type} [Fintype J] (hk : 2 ≤ k)
  (ν : Probe.Law J) (U : J → ER.Law)

def debit (k : ℕ) (B : (Fin (n+1) → J) → J) (b : Fin (n+2)) (c : Fin (n+1))
    (p q z : J) (h : Fin (n+2) → J) (u : Inputs (n+2)) :=
  if h b = p then (u b).val * (4 * child k B c q z (tail b h) (tail b u)) else 0

omit [Fintype J] in
theorem debit_eq (B : (Fin (n+1) → J) → J) (b : Fin (n+2)) (c : Fin (n+1))
    (p q z : J) (h : Fin (n+2) → J) (u : Inputs (n+2)) :
    pairPrice (k:=k) u h (buildOut B h) b c p q z = debit k B b c p q z h u := by
  by_cases hb : h b = p <;> by_cases he : B (tail b h) = q <;>
    by_cases hz : h (b.succAbove c) = z <;>
    simp [pairPrice,buildOut,debit,child,exteriorFee,hb,hz,
      show tail b h c = h (b.succAbove c) from rfl,
      show tail b u c = u (b.succAbove c) from rfl,he]
  ring

omit [Fintype J] in
include hk in
theorem debit_cont (B : (Fin (n+1) → J) → J) (b : Fin (n+2)) (c : Fin (n+1))
    (p q z : J) (h : Fin (n+2) → J) : Continuous (debit k B b c p q z h) := by
  unfold debit
  split
  · exact (continuous_subtypeVal.comp (continuous_apply b)).mul (continuous_const.mul
      ((child_cont hk _ _ _ _ _).comp (tail_cont b)))
  exact continuous_const

include hk in
theorem debit_raw (B : (Fin (n+1) → J) → J) (b : Fin (n+2)) (c : Fin (n+1))
    (p q z : J) :
    raw ν U (debit k B b c p q z) = 4 * μ ν U p * raw ν U (child k B c q z) := by
  let F (h : Fin (n+1) → J) (u : Inputs (n+1)) (t : UnitInterval) :=
    t.val * (4 * child k B c q z h u)
  have cf (h) : Continuous (fun x : Inputs (n+1) × UnitInterval => F h x.1 x.2) :=
    (continuous_subtypeVal.comp continuous_snd).mul (continuous_const.mul
      ((child_cont hk B c q z h).comp continuous_fst))
  refine (raw_pick ν U b p F cf).trans ?_
  simp only [F,integral_mul_const,raw_scale,μ,wild]
  ring

theorem sample_pair (B : (Fin (n+1) → J) → J) (b : Fin (n+2))
    (p q z : J) (x y : Fin k) (ne : x ≠ y) :
    avg (sample hk ν U B)
      (fun w => Macro.pairAt Prod.swap side (blanks p q) x y (Macro.unitAt z) w b) ≤
        4 * μ ν U p * weight ν U k B z q := by
  let f := fun w => Macro.pairAt Prod.swap side (blanks (k:=k) p q) x y (Macro.unitAt z) w b
  let g (h : Fin (n+2) → J) (u : Inputs (n+2)) := ∑ c, debit k B b c p q z h u
  rw [sample_avg]
  refine le_trans (b:=raw ν U g) ?_ ?_
  · apply raw_mono ν U (fun h => marked_avg_cont hk h (buildOut B h) f)
      (fun h => continuous_finsetSum _ fun c _ => debit_cont hk B b c p q z h)
    intro h u
    simpa only [g,debit_eq] using marked_pair hk u h (buildOut B h) b p q z x y ne
  unfold g
  rw [raw_sum ν U univ (fun c => debit k B b c p q z) (fun c h => debit_cont hk B b c p q z h)]
  simp only [debit_raw hk,weight,mul_sum,le_refl]

#print axioms sample_pair
end Response.ERLower.WordKernel
