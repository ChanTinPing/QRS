module

public import Response.ER.Raw
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (C : Type)

theorem two_tails {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (r j m : ℕ) :
    ((1+s)^j * H (draw V) (lost C j) m ∅) * H (raw V) (win C r) m ∅ ≤
    (1+s)^r * (1+(Fintype.card V:ℝ)⁻¹)^m * (1+s^2)^m := by
  let f (G : Graph V) := (1+s)^energy C G
  let g (G : Graph V) := (f G)⁻¹
  have hq : 1 ≤ 1+s := by linarith
  have hf (G : Graph V) : 0 < f G := by unfold f; positivity
  have hg (G : Graph V) : 0 < g G := inv_pos.mpr (hf G)
  have h1 (G : Graph V) (x y : V) : f G ≤ f (edge x y G) ∧ f (edge x y G) ≤ (1+s)*f G := by
    obtain ⟨a,b⟩ := one_edge C G x y
    exact ⟨pow_le_pow_right₀ hq a,(pow_le_pow_right₀ hq b).trans_eq (pow_succ' _ _)⟩
  have h2 (G : Graph V) (x y : V) : g (edge x y G) ≤ g G ∧ g G ≤ (1+s)*g (edge x y G) := by
    obtain ⟨a,b⟩ := h1 G x y
    have hp := hf G
    have hp' := hf (edge x y G)
    unfold g
    constructor
    · exact (inv_le_inv₀ hp' hp).mpr a
    · field_simp
      linarith
  have h3 := product_bound hs (f := f) (g := g) (fun G => (hf G).le) (fun G => (hg G).le)
    (fun G => (mul_inv_cancel₀ (hf G).ne').le) h1 h2 m ∅
  have h4 := raw_iter (g := g) (fun G => (hg G).le)
    (fun G x y => ⟨(h2 G x y).1,(h2 G x y).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (hg _).le)⟩) m ∅
  have h5 : (1+s)^j • (lost C j : Graph V → ℝ) ≤ f := by
    intro G
    rw [Pi.smul_apply,smul_eq_mul,lost_eq]
    split
    · rw [mul_zero]; exact (hf _).le
    · rename_i h; rw [mul_one]; exact pow_le_pow_right₀ hq (by omega : j ≤ energy C G)
  have h6 : win C r ≤ (1+s)^r • g := by
    intro G
    simp only [win,Pi.sub_apply,Pi.one_apply,lost_eq,Pi.smul_apply,smul_eq_mul]
    split
    · rename_i he
      rw [sub_zero,show g G = (f G)⁻¹ from rfl,← div_eq_mul_inv,one_le_div (hf _)]
      exact pow_le_pow_right₀ hq he
    · rw [sub_self]
      exact mul_nonneg (by positivity) (hg G).le
  have h7 := plain_mono (draw V) m h5 ∅
  have h8 := plain_mono (raw V) m h6 ∅
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at h7 h8
  have hn : 0 ≤ H (raw V) (win C r) m ∅ := H_nonneg _ _ (win_low C _) m ∅
  have hn' : 0 ≤ H (draw V) f m ∅ := H_nonneg _ _ (fun G => (hf G).le) m ∅
  apply le_trans (mul_le_mul h7 (h8.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) hn hn')
  calc
    _ = (1+s)^r * (1+(Fintype.card V:ℝ)⁻¹)^m *
          (H (draw V) f m ∅ * H (draw V) g m ∅) := by unfold H; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
end Response.ER.Delay
