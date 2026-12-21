module

public import ERRequestCost
public import ERPoolPalm
@[expose] public section

/-! Draw each oriented request directly from the port marginal. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

def marginal : Probe.Law A where
  w := supply hd π
  nonneg s := by
    unfold supply palm
    apply Probe.nonneg
    intro j
    apply Probe.nonneg
    intro w
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  total := by
    have pb : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
    apply mul_left_cancel₀ (show (2:ℝ)*B l ≠ 0 by positivity)
    rw [mul_sum,mul_one]
    simp_rw [← supply_mean hd π]
    rw [← avg_finset_sum']
    have counts (p : Z l × Tape l A k) :
        (∑ a, ∑ x, if (p.2 x).tag = a then (1:ℝ) else 0) = 2*B l := by
      rw [sum_comm]
      simp [Profile.Slots,mul_comm]
    simp only [counts,avg_const]

theorem rate_eq (hr : Function.Involutive rev) (μ : Probe.Law A) (s : A) :
    demandRate rev μ s = μ.w s + μ.w (rev s) := by
  have eq (x : A) : rev x = s ↔ x = rev s :=
    ⟨fun h => by rw [← h,hr x],fun h => by rw [h,hr s]⟩
  have e (x : A) : needs rev s x =
      (if x = rev s then (1:ℝ) else 0) + (if x = s then (1:ℝ) else 0) := by
    rw [needs,Fintype.sum_bool]
    simp [hr x,eq x]
  simp [demandRate,e,avg,add_comm,mul_add,sum_add_distrib]

theorem marginal_balanced (hr : Function.Involutive rev)
    (sym : ∀ s, supply hd π (rev s) = supply hd π s) :
    balanced hd (tapes π) rev (marginal hd π) := by
  intro s
  rw [rate_eq rev hr]
  unfold gives
  rw [supply_mean]
  simp only [marginal,sym]
  ring

end Response.ERLower.Macro
