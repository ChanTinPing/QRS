module

public import Response.SATModel.WholeRow
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

variable {k t : ℕ}

theorem bmass_pos (k : ℕ) : 0 < bmass k := by unfold bmass Q sampleMass;positivity

theorem fork_check {a b d : ℕ} (hd : 0 < d)
    (h : max (a^2) (b*d) * 10^14 ≤ min (a^2) (b*d) * 10^14 + 237*d^2) :
    |((a:ℝ)/d)^2 - b/d| ≤ 0.00000000000237 := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  have h₁ : a^2*10^14 ≤ b*d*10^14+237*d^2 :=
    (Nat.mul_le_mul_right _ (le_max_left _ _)).trans
      (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (min_le_right _ _)) _))
  have h₂ : b*d*10^14 ≤ a^2*10^14+237*d^2 :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans
      (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (min_le_left _ _)) _))
  have e₁ : (a:ℝ)^2*10^14 ≤ (b:ℝ)*d*10^14+237*(d:ℝ)^2 := by exact_mod_cast h₁
  have e₂ : (b:ℝ)*d*10^14 ≤ (a:ℝ)^2*10^14+237*(d:ℝ)^2 := by exact_mod_cast h₂
  rw [abs_le]; constructor <;> field_simp <;> linarith only [e₁,e₂]

theorem fork_row {m : ℕ} (h : passBlock t m = true) (hk : k < m) :
    tinyPair t k = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [passBlock,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hl
    · exact h.2
    · exact ih h.1 hl

theorem fork (ht : t ≤ 10) (hk : k < 128) :
    |((baseNum t k:ℝ)/bmass k)^2 - cellNum t k/bmass k| ≤ 0.00000000000237 := by
  have h := fork_row (scaleAll t ht) hk
  simp only [tinyPair,decide_eq_true_eq] at h
  exact fork_check (bmass_pos k) h

theorem hit_warning {P : Law} (hp : SAT.Regular P) (n : ℕ) :
    hit (warning P) n = moment P n ^ 2 := by
  cases n with
  | zero => simp [hit,moment]
  | succ n =>
    rw [hit_coord (alive_warning hp),warning_coord hp,vector_coord hp]

theorem sampled (ht : t ≤ 10) (hk : k < 128) :
    |hit (warning (updateLaw surrogate)) (2^t*k) - hit trial (2^t*k)| ≤
        0.0000000000024 := by
  rw [hit_warning (update_cost surrogate_alive).1, sq, abs_le]
  have h := actual_read ht hk
  have h₁ := h.times h
  have h₂ := trial_read ht hk
  have h₃ := abs_le.mp (fork ht hk)
  constructor <;> linarith only [h₁.cost,h₁.under,h₂.cost,h₂.under,h₃.1,h₃.2]

#print axioms sampled
end Response.SATModel.Field.Mesh
