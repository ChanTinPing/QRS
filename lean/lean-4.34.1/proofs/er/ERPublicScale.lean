module

public import ERTariffBalance
@[expose] public section

/-! Drop the tariff uniformly over the row, before passing to the
cutoff limit. The minimum stock mass may depend on the cutoff. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {l : ℕ}

omit [Nonempty A] in
theorem finite_cap (p : Probe.Law A) (h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin h → A, SATGraph.normalizer p.w z ≤ C := by
  refine ⟨∑ z : Fin h → A, |SATGraph.normalizer p.w z|,by positivity,fun z =>
    (le_abs_self _).trans (single_le_sum (f:=fun z => |SATGraph.normalizer p.w z|)
      (fun _ _ => abs_nonneg _) (mem_univ z))⟩

theorem tol_pos (i : ℕ) : 0 ≤ tolerance i := by unfold tolerance; positivity

theorem clip_cost {d : ℝ} (hd : 0 < d) (l : ℕ) (p : Probe.Law A) {p₀ ε : ℝ}
    (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, n ≤ N d l i → ∀ [Nonempty (Slots (n*B l))]
      [NeZero (reserveSlots l i)] {m : ℕ} {rev : A → A} {Z Y U : Type}
      [Fintype Z] [Fintype Y] [Fintype U]
      (b : SingleStage rev Z Y (Slots (n*B l)) m (2*B l) (reserveSlots l i))
      (star : U → Fin (2*B l) → A) (layout : Slots (B l) ≃ Fin (2*B l))
      (q : Probe.Law (Macro.Z l)) (u : Macro.Z l → Probe.Law U)
      (near : b.NearStock p (tolerance i)) (j : Macro.Z l),
      (∑ t ∈ range (depths i), (b.repairEntropy (u j) star layout t + entropy q -
          b.addEntropy star layout q u t)) ≤
        b.publicBill star layout q u p near (tol_pos i) h₀ hp₀ (depths i) +
          (depths i:ℝ)*ε := by
  obtain ⟨C,hC,hc⟩ := finite_cap p (2*B l)
  have hn : 40*(2*B l) ≠ 0 := by have := B_pos l; omega
  filter_upwards [clip_top.eventually (eventually_ge_atTop (1:ℝ)), clip_cap l,
    clip_balance hd A l, ((slack_limit (2*B l) C p₀).comp clip_top).eventually
      (gt_mem_nhds he), ((tendsto_pow_atTop hn).comp clip_top).eventually
      (eventually_ge_atTop C)] with i hi cap bal small large
  intro n top inst hnz m rev Z Y U _ _ _ b star layout q u near j
  have pos : 0 < clipScale i := by linarith
  have hp : (reserveSlots l i:ℝ)^(2*B l) ≤ clipScale i^(40*(2*B l)) := by
    rw [pow_mul (clipScale i) 40]
    exact pow_le_pow_left₀ (by positivity) cap _
  have fee := row_upper (h:=2*B l) pos h₀ hC (tol_pos i) (clip_tol hi)
    ((le_self_pow₀ hi (by decide : 18 ≠ 0)).trans (clip_reserve l i)) (bal n top)
  have left := b.public_price star layout q u p near (tol_pos i) h₀ hp₀ j (depths i)
    (inv_pos.mpr pos).le hC hp large hc (inv_pos.mpr pos)
  apply le_of_mul_le_mul_left _ (show 0 < 4*((clipScale i)⁻¹)^3 by positivity)
  rw [mul_add,← mul_assoc _ (depths i:ℝ) ε]
  exact left.trans (add_le_add le_rfl (fee.trans
    (mul_le_mul_of_nonneg_left (le_of_lt small) (by positivity))))

#print axioms clip_cost
end Response.ERLower.Macro
