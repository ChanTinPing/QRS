module

public import Response.ER.Reject
public import Response.ER.Iid
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Probe
variable {X C I : Type} [Fintype X] (μ : Law X) (i : C)

theorem exists_map {m : ℕ} {F : Family X C} (h : 0 < survives μ m F) : F.Nonempty := by
  have ht : Antitone (fun n => survives μ n F) :=
    antitone_nat_of_succ_le fun n => decreasing μ n F
  have h0 := h.trans_le (ht (Nat.zero_le m))
  by_contra hn
  simp [survives,hn] at h0

open scoped Classical in
def mark (i : C) (σ : X → Option C) (x : X) : ℝ := if σ x = some i then 1 else 0

def cost (i : C) (s : Finset I) (a : I → X) (σ : X → Option C) :=
  ∑ v ∈ s, mark i σ (a v)

variable [Fintype C]
open scoped Classical in
def best (i : C) (s : Finset I) (a : I → X) (F : Family X C) : X → Option C :=
  if h : F.Nonempty then
    (F.toFinset.exists_min_image (cost i s a) (Set.toFinset_nonempty.mpr h)).choose
  else fun _ => none

theorem spec (s : Finset I) (a : I → X) {F : Family X C} (h : F.Nonempty) :
    best i s a F ∈ F ∧ ∀ σ ∈ F, cost i s a (best i s a F) ≤ cost i s a σ := by
  classical
  rw [best,dite_eq_left h]
  simpa only [Set.mem_toFinset] using
    (F.toFinset.exists_min_image (cost i s a) (Set.toFinset_nonempty.mpr h)).choose_spec

variable [Fintype I] [DecidableEq I]

theorem adaptive {t b : ℕ} (hb : 0 < b) {δ : ℝ} (hd : 0 ≤ δ)
    (s : Finset I) (F : Family X C)
    (ht : b + s.card ≤ t)
    (h : 2 * exp (-δ^2 * b) * (4*t : ℝ)^s.card ≤ survives μ (b+s.card) F) :
    avg (iid μ I) (fun a => cost i s a (best i s a F)) ≤ s.card * δ := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [cost]
  | @insert v s hv ih =>
    rw [card_insert_of_notMem hv] at ht h ⊢
    let m := b+s.card
    let R := 2 * exp (-δ^2 * b)
    let S := survives μ (m+1) F
    let G (x : X) := if survives μ m (avoid i x F) < S/(4*(↑(m+1:ℕ):ℝ)) then F else avoid i x F
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    have hr : 0 < R := by unfold R; positivity
    have hs : R ≤ S := by
      apply le_trans _ h
      exact le_mul_of_one_le_right hr.le (one_le_pow₀ (by linarith))
    have hF := exists_map μ (hr.trans_le hs)
    have hg (x : X) : R * (4*t:ℝ)^s.card ≤ survives μ m (G x) := by
      have h₁ : R * (4*t:ℝ)^s.card ≤ S/(4*(↑(m+1:ℕ):ℝ)) := by
        apply (le_div_iff₀ (by positivity)).mpr
        rw [pow_succ (4*t:ℝ),← mul_assoc] at h
        apply le_trans _ h
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m+1 ≤ t)) (by norm_num)
      unfold G
      split
      · exact h₁.trans ((div_le_self (hr.trans_le hs).le (by push_cast; linarith)).trans
          (decreasing μ m F))
      · exact h₁.trans (by linarith)
    have he : avg μ (reject μ i (m+1) F) ≤ δ := by
      have h₂ := rejection_exp μ i (Nat.succ_pos m) F
      have hx : exp (-δ^2 * b) ≤ exp (-(avg μ (reject μ i (m+1) F))^2 * (↑(m+1:ℕ):ℝ)) :=
        le_trans (by unfold S R at hs; linarith) h₂
      have hx' := Real.exp_le_exp.mp hx
      have hmb : (b:ℝ) ≤ ↑(m+1:ℕ) := by exact_mod_cast (by omega : b ≤ m+1)
      have hb' : 0 < (b:ℝ) := by positivity
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left hmb (sq_nonneg (avg μ (reject μ i (m+1) F))),
        mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hn hd (by decide : (2:ℕ) ≠ 0))) hb']
    rw [refresh μ v]
    apply le_trans (b := avg μ (fun x => reject μ i (m+1) F x + s.card * δ))
    · apply mono μ
      intro x
      have hG := exists_map μ (lt_of_lt_of_le (by positivity) (hg x))
      have hi := ih (G x) (by omega) (hg x)
      apply le_trans _ (add_le_add le_rfl hi)
      rw [← avg_const (iid μ I) (reject μ i (m+1) F x),← add]
      apply mono
      intro a
      let σ := best i s a (G x)
      have hσ : σ ∈ G x := (spec i s a hG).1
      have hσ' : σ ∈ F := by unfold G at hσ; split at hσ; exact hσ; exact hσ.1
      apply ((spec i _ _ hF).2 σ hσ').trans
      unfold cost
      rw [sum_insert hv,Function.update_self]
      apply add_le_add
      · unfold reject
        rw [Nat.add_sub_cancel]
        unfold G at hσ
        split at hσ
        · rename_i hh
          rw [ite_eq_left hh]
          unfold mark
          split <;> norm_num
        · rename_i hh
          rw [ite_eq_right hh,mark,ite_eq_right hσ.2]
      · apply le_of_eq
        apply sum_congr rfl
        intro w hw
        rw [Function.update_of_ne (by rintro rfl; contradiction : w ≠ v)]
    · rw [add,avg_const,Nat.cast_add,Nat.cast_one]
      linarith
end Response.ER.Probe
