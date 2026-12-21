module

public import ERRequestDeficit
public import ERRequestStage
@[expose] public section

/-! A fixed alphabet suffices. For each of its symbols, the expected
deficit charge grows at most as the square root of the total edge count. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (κ : Z l → Probe.Law (Tape l A k))
    (rev : A → A) (μ : Probe.Law A)

def balanced := ∀ s, avg (joint hd κ) (gives s) = (B l:ℝ) * demandRate rev μ s

def fluctuation (s : A) :=
  (√(avg (joint hd κ) (fun x => (gives s x - (B l:ℝ) * demandRate rev μ s)^2)) +
    √(avg μ (fun x => (needs rev s x - demandRate rev μ s)^2))) / demandRate rev μ s

private theorem centered_at {X : Type} [Fintype X] (p : Probe.Law X) (f : X → ℝ)
    {c : ℝ} (eq : avg p f = c) : avg p (fun x => f x - c) = 0 := by
  have e : avg p (fun x => f x - c) = avg p f - avg p (fun _ => c) := by
    simp only [avg,mul_sub,sum_sub_distrib]
  rw [e,avg_const,eq,sub_self]

theorem request_avg {n : ℕ} (i : ℕ) (f : (Fin n → A) → ℝ) :
    withDraws hd κ (tags μ n) i (fun _ p => f p.2) = avg (tags μ n) f := by
  simp only [withDraws,draws_avg,avg_const]

set_option maxHeartbeats 600000 in
theorem debit_avg (hb : balanced hd κ rev μ) (s : A) (i h : ℕ) :
    withDraws hd κ (tags μ (M d l i - h)) i (fun z p => debit rev μ h s z p.1 p.2) ≤
      √(M d l i:ℝ) * fluctuation hd κ rev μ s := by
  let n := M d l i - h
  have hr := request_avg hd κ μ (n:=n) i
  by_cases hz : demandRate rev μ s = 0
  · simp only [debit,hz,ite_true,fluctuation,div_zero,mul_zero]
    rw [hr (fun a => (h:ℝ) * ∑ j, needs rev s (a j)),Probe.scale]
    unfold tags
    rw [macro_sum,show avg μ (needs rev s) = 0 from hz,mul_zero,mul_zero]
  have low : (N d l i:ℝ) ≤ M d l i := by
    exact_mod_cast Nat.le_mul_of_pos_right (N d l i) (B_pos l)
  have high : (n:ℝ) ≤ M d l i := by exact_mod_cast Nat.sub_le _ _
  let f := fun x : Z l × Tape l A k => gives s x - (B l:ℝ)*demandRate rev μ s
  let g := fun x => needs rev s x - demandRate rev μ s
  have hs := (draws_abs hd κ (tags μ n) f (centered_at _ _ (hb s)) i).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt low) (Real.sqrt_nonneg _))
  have ha := (hr (fun a => |∑ j, g (a j)|)).le.trans
    ((macro_abs μ g (centered_at μ (needs rev s) rfl) n).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt high) (Real.sqrt_nonneg _)))
  unfold withDraws at hs ha ⊢
  simp only [debit,ite_eq_right hz,div_eq_mul_inv,Probe.scale_right,Probe.add]
  rw [fluctuation,div_eq_mul_inv,← mul_assoc,mul_add]
  exact mul_le_mul_of_nonneg_right (add_le_add hs ha) (inv_nonneg.mpr (rate_nonneg rev μ s))

end Response.ERLower.Macro
