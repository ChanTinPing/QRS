module

public import Response.ER.Condition
public import Response.ER.Peel
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Probe
variable {X C J Y : Type} [Fintype X] [Fintype C] [DecidableEq C]
  [Fintype J] [DecidableEq J] [Fintype Y] [Nonempty Y] [DecidableEq Y]
  (μ : Law X)

def Ready (J Y : Type) [Fintype J] [Fintype Y] (t : ℕ) (S δ : ℝ) :=
  let N := Fintype.card (J × Y)
  0 ≤ δ ∧ ∃ b : ℕ, 0 < b ∧ t = b+N ∧ 2 * exp (-δ^2 * b) * (4*t:ℝ)^N ≤ S

omit [DecidableEq C] in
theorem level {t : ℕ} {S δ : ℝ} (hr : Ready J Y t S δ)
    {T : Finset C} {F : Family X C} {g : (J → X) → ℝ}
    (ht : T.Nonempty) (hs : S ≤ survives μ t F) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hf : Forces T F g)
    (P : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ P n)
    (hp : ∀ (s : Finset J) x, avg (iid μ J) (fun y => g (splice sᶜ x y)) ≤ P s.card)
    (D : ℝ) (hD : ∀ j : J → Y, moment j univ P ≤ rate J Y * D) :
    avg (iid μ J) g ≤ (Fintype.card J:ℝ)^2 * δ * D := by
  obtain ⟨hd,b,hb,rfl,he⟩ := hr
  obtain ⟨i,hi⟩ := ht
  have h (x : J → X) (σ : X → Option C) (hσ : σ ∈ F) :
      g x ≤ ∑ u, mark i σ (x u) := by
    have hz (u : J) (_ : u ∈ univ) : 0 ≤ mark i σ (x u) := by unfold mark; split <;> norm_num
    by_cases hx : g x = 0
    · rw [hx]; exact sum_nonneg hz
    obtain ⟨u,hu⟩ := hf x hx σ hσ i hi
    apply (hg x).2.trans
    apply le_trans _ (single_le_sum hz (mem_univ u))
    rw [mark,ite_eq_left hu]
  apply le_trans (array μ (iid (uniform Y) J) g i (fun x => (hg x).1) h P hp0 hp hb hd (he.trans hs))
  have hv := (mono (iid (uniform Y) J) hD).trans_eq (avg_const _ _)
  apply le_trans (mul_le_mul_of_nonneg_left hv (by positivity))
  simp only [Fintype.card_prod,Nat.cast_mul,rate]
  have hy : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp

omit [DecidableEq C] in
theorem layer_one {t : ℕ} {S δ : ℝ} (hr : Ready J Unit t S δ) :
    Mass μ J C t 1 S ((Fintype.card J:ℝ)^2 * δ) := by
  intro T F g hc hs hg hf
  rw [← mul_one ((Fintype.card J:ℝ)^2 * δ)]
  apply level μ hr (card_pos.mp (by omega)) hs hg hf (fun _ => 1) (by simp) _ 1
  · intro j
    rw [mul_one]
    exact first j _
  · intro s x
    exact (mono _ (fun _ => (hg _).2)).trans_eq (avg_const _ _)

theorem layer_two {t : ℕ} {S δ A : ℝ} (hr : Ready J Y t (3*S) δ)
    (hs0 : 0 ≤ S) (ha : 0 ≤ A) (h1 : Mass μ J C t 1 S A) :
    Mass μ J C t 2 (3*S) ((Fintype.card J:ℝ)^2 * δ * (A + rate J Y)) := by
  intro T F g hc hs hg hf
  apply level μ hr (card_pos.mp (by omega)) hs hg hf
    (fun n => if n = 1 then A else 1) (by intro n; split <;> first | assumption | norm_num)
    _ _ (fun j => two j ha _)
  intro s x
  split
  · rename_i h
    exact condition μ h1 s T F g (by omega) (by omega) hs0 (by simpa [h] using hs) hg hf x
  exact (mono _ (fun _ => (hg _).2)).trans_eq (avg_const _ _)

theorem layer_three {t : ℕ} {S δ A B : ℝ} (hr : Ready J Y t (9*S) δ)
    (hs0 : 0 ≤ S) (ha : 0 ≤ A) (hb : 0 ≤ B) (h1 : Mass μ J C t 1 S A)
    (h2 : Mass μ J C t 2 (3*S) B) :
    Mass μ J C t 3 (9*S)
      ((Fintype.card J:ℝ)^2 * δ * (B + rate J Y * (A + rate J Y))) := by
  intro T F g hc hs hg hf
  apply level μ hr (card_pos.mp (by omega)) hs hg hf
    (fun n => if n = 1 then B else if n = 2 then A else 1)
    (by intro n; split_ifs <;> first | assumption | norm_num)
    _ _ (fun j => three j hb ha _)
  intro s x
  split
  · rename_i h
    exact condition μ h2 s T F g (by omega) (by omega) (by positivity)
      (by rw [h]; nlinarith) hg hf x
  split
  · rename_i h
    exact condition μ h1 s T F g (by omega) (by omega) hs0
      (by rw [h]; nlinarith) hg hf x
  exact (mono _ (fun _ => (hg _).2)).trans_eq (avg_const _ _)
end Response.ER.Probe
