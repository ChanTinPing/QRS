module

public import ERPoolState
@[expose] public section

/-! A one-star path formula for the full marked sample. Reversal
symmetry handles unused tags without a positive-mass assumption. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

theorem flow_zero (f : Mark A k → ℝ) (s : Mark A k)
    (hz : supply hd π (rev s.1) = 0) : avg (joint hd (tapes π)) (flowAt rev f s) = 0 := by
  let P := joint hd (tapes π)
  let c (p : Z l × Tape l A k) (x : Slots (B l)) :=
    if (p.2 x).tag = rev s.1 then (1:ℝ) else 0
  have nn (p x) : 0 ≤ c p x := by unfold c; split <;> norm_num
  have zero : ∑ p, P.w p * ∑ x, c p x = 0 := by
    have := supply_mean hd π (rev s.1)
    rw [hz,mul_zero] at this
    exact this
  have parts := (sum_eq_zero_iff_of_nonneg (fun p _ => mul_nonneg (P.nonneg p)
    (sum_nonneg fun x _ => nn p x))).mp zero
  apply sum_eq_zero
  intro p hp
  rcases mul_eq_zero.mp (parts p hp) with h|h
  · exact mul_eq_zero_of_left h _
  have none (x) : (p.2 x).tag ≠ rev s.1 := by
    have hx := (sum_eq_zero_iff_of_nonneg (fun x _ => nn p x)).mp h x (mem_univ x)
    intro e
    simp [c,e] at hx
  simp [flowAt,none]

theorem path_centered (sym : ∀ a, supply hd π (rev a) = supply hd π a) :
    centered hd (tapes π) rev (iterate hd π rev) := by
  intro s n
  let v := iterate hd π rev
  let give (u : Z l × Tape l A k) := ∑ x, if (u.2 x).tag = s.1 then (1:ℝ) else 0
  have eq (u : Z l × Tape l A k) :
      rowValue rev v s n u = flowAt rev (v n) s u - give u * v (n+1) s := by
    unfold rowValue chargeAt
    rw [sum_sub_distrib]
    congr 1
    unfold give
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by
      by_cases h : (u.2 x).tag = s.1 <;> simp [ink,h]
  change avg (joint hd (tapes π)) (rowValue rev v s n) = 0
  rw [funext eq]
  rw [avg_sub,scale_right,sub_eq_zero]
  unfold give
  rw [supply_mean]
  by_cases h : supply hd π s.1 = 0
  · rw [flow_zero hd π rev _ s ((sym _).trans h),h,mul_zero,zero_mul]
  rw [flow_mean]
  change _ = _ * (advance hd π rev (v n) s / supply hd π s.1)
  rw [mul_assoc _ (supply hd π s.1),mul_div_cancel₀ _ h]

variable (H : ℕ → ℕ → ℕ)
    {C : ℕ → Type} [∀ l, Fintype (C l)] (ρ : ∀ l, C l → C l)
    (P : ∀ l, Stars l (C l) k)
    {R : ℕ → ℕ → Type} [∀ l i, Fintype (R l i)] (req : ∀ l i, Probe.Law (R l i))
    (shuffle : ∀ l i, (Slots (M d l i) → C l) → R l i → Probe.Law (Shuffle (M d l i)))

def PathDecay :=
  ∀ ε > 0, ∃ r : ℕ, ∀ᶠ l in atTop,
    pathMass hd (P l) (iterate hd (P l) (ρ l) r) ≤ ε

theorem matrix_of_path (sym : ∀ᶠ l in atTop, ∀ a, supply hd (P l) (ρ l a) = supply hd (P l) a)
    (paths : PathDecay hd ρ P) : MatrixDecay hd ρ (fun l => tapes (P l)) := by
  intro ε he
  obtain ⟨r,h⟩ := paths (ε/2) (half_pos he)
  refine ⟨r,?_⟩
  filter_upwards [sym,h] with l sy low
  refine ⟨iterate hd (P l) (ρ l),fun _ => rfl,path_centered hd (P l) (ρ l) sy,?_⟩
  rw [root_mean]
  have pb : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
  rw [div_le_iff₀ pb]
  linarith only [mul_le_mul_of_nonneg_left low pb.le]

theorem decay_of_stars (hr : ∀ l, Function.Involutive (ρ l))
    {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (reserve : ∀ᶠ l in atTop, ∀ᶠ i in atTop, (H l i:ℝ) ≤ (host i:ℝ)^a)
    (send : ∀ l, C l → Option (Fin k))
    (valid : ∀ᶠ l in atTop, starRules (ρ l) (send l) (P l))
    (sym : ∀ᶠ l in atTop, ∀ b, supply hd (P l) (ρ l b) = supply hd (P l) b)
    (fail : RareFailure (fun l => tapes (P l)) req shuffle hd H ρ)
    (paths : PathDecay hd ρ P) :
    Decay hd H (markedLaw (fun l => tapes (P l)) req shuffle) :=
  decay_of_matrix hd H ρ (fun l => tapes (P l)) req shuffle hr ha lt reserve send
    (valid.mono fun _ => honest_star _ _) fail (matrix_of_path hd ρ P sym paths)

#print axioms decay_of_stars
end Response.ERLower.Macro
