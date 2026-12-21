module

public import ZigzagPosMomGrid
@[expose] public section

/-! Gating the actual graph weights. A pair law uses its retained
count, but the deterministic discount allows the full event on the
left. Both bounds use the same threshold and the same ordinary law. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b : ℕ} {hb : 3 ≤ b} {Z Θ h t ε u : ℝ}

def gated (b : ℕ) (h : ℝ) (w : Graph x → ℝ) (G : Graph x) := w G*step h (Y b G)

theorem ev_mul (env : Bool) (m : Mark x b) (hb : 3 ≤ b) (f : ℝ → ℝ) :
    (graphLaw env m hb).ev f * finiteMean (term env m) =
      finiteMean (fun G => term env m G*f (sample env m G)) := by
  rw [graphLaw_apply,finiteMean,finiteMean,← mul_div_assoc,
    div_mul_cancel₀ _ (total_pos env m hb).ne']

theorem mean_nn (env : Bool) (m : Mark x b) : 0 ≤ finiteMean (term env m) :=
  div_nonneg (sum_nonneg fun _ _ => term_nn ..) (by positivity)

theorem Window.single (a : Window (x:=x) hb Z Θ h t ε)
    (m : Mark x b) (hm : Layout false m.forced m.field m.tag Z Θ) :
    (tail x b h-ε)*finiteMean (m.weight sets) ≤ finiteMean (gated b h (m.weight sets)) := by
  exact (mul_le_mul_of_nonneg_right (a.left m hm) (mean_nn false m)).trans_eq (ev_mul ..)

theorem gated_le (m : Mark x b) (h t : ℝ) (p : 0 < expected x b)
    (un : 0 ≤ u) (lo : ∀ i, u ≤ m.tag i) (G : Graph x) :
    gated b h (m.weight sets) G ≤
      term true m G*(step (h-t) (sample true m G)+exp (-u*(t*√(expected x b)))) := by
  let C := √(expected x b)
  have cp : 0 < C := by unfold C; positivity
  have a : h ≤ Y b G ↔ h*C+expected x b ≤ MarkedTerm.fullHits (sets (b:=b)) G := by
    unfold Y
    rw [le_div_iff₀ cp]
    exact le_sub_iff_add_le
  have e : h-t ≤ (m.keptHits sets G-expected x b)/C ↔ h*C+expected x b-t*C ≤ m.keptHits sets G := by
    rw [le_div_iff₀ cp,le_sub_iff_add_le]
    ring_nf
  have r : (m.keptHits sets G-expected x b)/C ≤ sample true m G :=
    div_le_div_of_nonneg_right (sub_le_sub (le_add_of_nonneg_right (pad_nn true m.forced m.tag)) le_rfl) cp.le
  have y : step (h-t) ((m.keptHits sets G-expected x b)/C) ≤ step (h-t) (sample true m G) := by
    unfold step
    split_ifs <;> linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add y (le_refl (exp (-u*(t*√(expected x b))))))
    (term_nn true m G))
  unfold gated step
  simp only [a,e]
  rw [mul_ite,mul_one,mul_zero,mul_comm (term true m G)]
  exact m.event_discount sets un lo _ _ G

theorem Window.pair (a : Window (x:=x) hb Z Θ h t ε)
    (m : Mark x b) (hm : Layout true m.forced m.field m.tag Z Θ)
    (p : 0 < expected x b) (un : 0 ≤ u) (lo : ∀ i, u ≤ m.tag i)
    (small : exp (-u*(t*√(expected x b))) ≤ ε) :
    finiteMean (gated b h (m.weight sets)) ≤
      (tail x b h+2*ε)*finiteMean (m.envelope sets) := by
  let r := exp (-u*(t*√(expected x b)))
  have e := a.right m hm
  have bnd : (graphLaw true m hb).ev (fun y => step (h-t) y+r) ≤ tail x b h+2*ε := by
    rw [Law.plus _ _ (fun _ => r),Law.const]
    linarith only [e,show r ≤ ε from small]
  have z := mul_le_mul_of_nonneg_right bnd (mean_nn true m)
  rw [ev_mul] at z
  exact (div_le_div_of_nonneg_right (sum_le_sum (fun G _ => gated_le m h t p un lo G))
    (by positivity : 0 ≤ (Fintype.card (Graph x) : ℝ))).trans z

#print axioms Window.pair
end CountGate

end Response.Zigzag.Replica.FibreRepair
