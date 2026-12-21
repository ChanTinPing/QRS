module

public import Response.Regular.TwinErrors
@[expose] public section

open Finset Real Filter Topology Equiv
open Response.Regular.Residual Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n j : ℕ} {p η δ ρ : ℝ} {g : FixedInput (Fin k) n p}

theorem colouring {P : StarProfile V E g η} {φ : E × Bool ≃ V × Fin (n+1)}
    {u : Finset (Msg V k n)} {σ : Perm (E × Bool)}
    (cut : Cut P (groupedNet φ σ) u j δ ρ) (h : u.Nonempty) :
    ∃ a : V → Fin k, ∀ e : E, a (φ (σ (e,false))).1 ≠ a (φ (σ (e,true))).1 := by
  rcases cut with z|⟨bad,L,b,r,t,B,_,_,ht,_,_,_,_,_,ok,_⟩
  · exact (h.ne_empty z).elim
  obtain ⟨m,hm⟩ := h
  have large := plenty colourTest (ok m hm) (turns φ σ) (by
    intro i v c
    unfold colourTest
    split <;> norm_num) ht
  have pos : 0 < 2*(colours (groupedNet φ σ) colourTest (2*t) m).card :=
    lt_of_lt_of_le (by positivity) large
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (colours (groupedNet φ σ) colourTest (2*t) m).card by omega)
  refine ⟨a,fun e => ?_⟩
  exact transfers φ σ (proper _ _ _ (ok m hm) ha) (e,false)

theorem shrink_slack {ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (j : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ ε ∧
      ∀ η, η ≤ α → exp η-1 ≤ min δ (1/((j:ℝ)+1))/2 := by
  let z := min δ (1/((j:ℝ)+1))/2
  have u : 0 < z := by unfold z; positivity
  have v := log_pos (show (1:ℝ) < 1+z by linarith)
  refine ⟨min ε (log (1+z)),by positivity,min_le_left _ _,fun η h => ?_⟩
  have e := exp_le_exp.mpr (h.trans (min_le_right _ _))
  rw [exp_log (by positivity)] at e
  exact sub_le_iff_le_add.mpr (e.trans_eq (add_comm _ _))

end Response.Regular.Twin
