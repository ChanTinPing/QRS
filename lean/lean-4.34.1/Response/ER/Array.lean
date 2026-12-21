module

public import Response.ER.Adaptive
public import Response.ER.Transversal
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Probe
variable {X C I J Y : Type} [Fintype X] (μ : Law X) [Fintype I]

theorem dual_bound (d w : X → I → ℝ) (hw : ∀ x v, w x v ^ 2 = w x v)
    {A B D : ℝ} (_ha : 0 ≤ A) (hd : 0 ≤ D)
    (hz : A ≤ avg μ (fun x => ∑ v, w x v * d x v))
    (hb : avg μ (fun x => ∑ v, w x v) ≤ B)
    (he : avg μ (fun x => ∑ v, d x v ^ 2) ≤ A * D) : A ≤ B * D := by
  have h (z : ℝ) (hpos : 0 ≤ z) : 2*z*A ≤ z^2*B + A*D := by
    apply le_trans (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*z))
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg z)) he)
    rw [← scale,← scale,← add]
    apply mono
    intro x
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have h₁ := sq_nonneg (z*w x v - d x v)
    rw [sub_sq,mul_pow,hw] at h₁
    linarith
  rcases hd.eq_or_lt with hD|hD
  · subst D
    rw [mul_zero]
    by_contra! hA
    have hk : 0 ≤ B := le_trans (nonneg μ (fun x => sum_nonneg fun v _ =>
      (sq_nonneg _).trans_eq (hw x v))) hb
    let z := A/(B+1)
    have hp : 0 < z := by unfold z; positivity
    have heq : z*(B+1)=A := div_mul_cancel₀ _ (by positivity)
    nlinarith [h z hp.le,congrArg (fun r => z*r) heq,mul_pos hp hA]
  · apply le_of_mul_le_mul_right _ hD
    nlinarith [h D hd]

variable [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
variable (τ : Law (J → Y)) (g : (J → X) → ℝ) (i : C)

omit [Fintype X] in
theorem cover {F : Family X C} (hnn : ∀ x, 0 ≤ g x) (h : ∀ x, ∀ σ ∈ F, g x ≤ ∑ u, mark i σ (x u))
    (a : J × Y → X) {σ : X → Option C} (hσ : σ ∈ F) :
    avg τ (fun j => g (a ∘ pick j)) ≤ ∑ v, mark i σ (a v) * deg τ g a v := by
  simp only [deg,← scale,← avg_sum]
  apply mono
  intro j
  rw [Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,← sum_mul]
  change _ ≤ (∑ u, mark i σ ((a ∘ pick j) u)) * g (a ∘ pick j)
  have hv := h (a ∘ pick j) σ hσ
  by_cases hg : g (a ∘ pick j) = 0
  · rw [hg,mul_zero]
  have ht : ∃ u, σ ((a ∘ pick j) u) = some i := by
    by_contra! hn
    simp only [mark,hn,ite_false,sum_const_zero] at hv
    exact hg (le_antisymm hv (hnn _))
  obtain ⟨u,hu⟩ := ht
  apply le_mul_of_one_le_left
  · exact hnn _
  apply le_trans _ (single_le_sum (f := fun u => mark i σ ((a ∘ pick j) u))
    (fun v _ => by unfold mark; split <;> norm_num) (mem_univ u))
  rw [mark,ite_eq_left hu]

variable [Fintype C]
theorem array {F : Family X C} (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, ∀ σ ∈ F, g x ≤ ∑ u, mark i σ (x u))
    (P : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ P n)
    (hp : ∀ (s : Finset J) x, avg (iid μ J) (fun y => g (splice sᶜ x y)) ≤ P s.card)
    {b : ℕ} (hb : 0 < b) {δ : ℝ} (hd : 0 ≤ δ)
    (hs : let N := Fintype.card (J × Y)
          2 * exp (-δ^2 * b) * (4*↑(b+N):ℝ)^N ≤ survives μ (b+N) F) :
    avg (iid μ J) g ≤ (Fintype.card (J × Y):ℝ) * δ *
      avg τ (fun j => avg τ (fun l => ((shared j l).card : ℝ) * P (shared j l).card)) := by
  let s := (univ : Finset (J × Y))
  have hh : 0 < survives μ (b+s.card) F := lt_of_lt_of_le (by positivity) hs
  have hf := exists_map μ hh
  apply dual_bound (iid μ (J × Y)) (deg τ g) (fun a v => mark i (best i s a F) (a v))
    (fun _ _ => by unfold mark; split <;> norm_num) (nonneg _ hg)
    (nonneg _ (fun _ => nonneg _ (fun _ => mul_nonneg (by positivity) (hp0 _)))) _
    (adaptive μ i hb hd s F le_rfl hs) (second μ τ g hg P hp)
  apply le_trans _ (mono _ fun a => cover τ g i hg h a (spec i s a hf).1)
  rw [swap]
  simp only [marginal μ _ (inj _),avg_const,le_refl]
end Response.ER.Probe
