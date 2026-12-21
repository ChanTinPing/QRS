module

public import Response.Overlap.WindowCost
public import Response.Overlap.Band
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {k d δ b c v R : ℝ}

def Allow (k d δ v : ℝ) (x : I → ℝ) (R : ℝ) : Prop :=
  ((∀ j, x j ≤ 1-δ) → R ≤ G k d x + v*rel k x) ∧
  (∀ j, 1-δ < x j → R ≤ G k d x + 0.0001*(1-x j) + 0.005/(k-1))

theorem allow (h : Row k x) (hk : 2 < k) (hv : 0 ≤ v) (δ : ℝ) :
    Allow k d δ v x (G k d x) := by
  refine ⟨fun _ => le_add_of_nonneg_right (mul_nonneg hv (h.nonneg (by linarith))),?_⟩
  intro j _
  have hn := (single_le_sum (f := x) (fun i _ => h.nn i) (mem_univ j)).trans h.total.le
  have hm : 0 < k-1 := by linarith
  linarith [show 0 ≤ 0.005/(k-1) by positivity]

theorem classify (H : Window k d) (B : Band k d δ b c v) (h : Row k x)
    (ha : Allow k d δ v x R) :
    (Flat k x R ∧ ∀ j, x j < δ) ∨
    (∃ j, Peak k x R j ∧ 1-δ < x j) ∨ R ≤ -1 := by
  have hk : 2 < k := by linarith [H.size]
  by_cases h1 : ∀ j, x j ≤ 1-δ
  · by_cases h2 : ∀ j, x j < δ
    · refine Or.inl ⟨H.flat h (fun j => (h2 j).le.trans B.top) ?_,h2⟩
      exact (ha.1 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        B.allowance (h.nonneg (by linarith))))
    push Not at h2
    obtain ⟨j,hj⟩ := h2
    exact Or.inr (.inr (B.far h hk H.nn (ha.1 h1) h1 j hj))
  push Not at h1
  obtain ⟨j,hj⟩ := h1
  refine Or.inr (.inl ⟨j,H.peak h j ?_ ?_ (ha.2 j hj),hj⟩)
  · unfold mass
    linarith [add_sum_erase univ x (mem_univ j),h.total]
  exact (mul_le_mul_of_nonneg_left (by linarith : 1-x j ≤ δ) (by positivity)).trans B.cap

theorem bounded (H : Window k d) (B : Band k d δ b c v) (h : Row k x)
    (ha : Allow k d δ v x R) : R ≤ 0.6/k := by
  have hp : 0 < k := by linarith [H.size]
  have hn : 0 ≤ 0.6/k := by positivity
  rcases classify H B h ha with he|⟨j,hj,_⟩|he
  · exact he.1.nonpos.trans hn
  · rw [le_div_iff₀ hp,mul_comm]
    simpa [mass] using hj.narrow ∅ (by simp) (by simp)
  linarith
end Response.Overlap
