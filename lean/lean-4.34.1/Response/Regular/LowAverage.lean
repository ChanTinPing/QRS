module

public import Response.Regular.LowCover
public import Response.Regular.LowCount
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {k n : ℕ} {p t δ : ℝ} {g : FixedInput (Fin k) n p}

theorem average (P : StarProfile V E g t) (h : 0 < Fintype.card V)
    (φ : E × Bool ≃ V × Fin (n+1)) (u : Perm (E × Bool) → Finset (Twin.Msg V k n))
    (ok : ∀ σ, u σ ⊆ messageFamily φ (typeSet V P.t) σ) :
    permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) ≤
      ∑ x ∈ pool P h δ, matching Prod.swap (labels φ wordPorts x) := by
  unfold permAvg matching
  conv_rhs => rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  have size := (card_le_card (cover (δ:=δ) P h φ σ _ (ok σ))).trans card_image_le
  refine (Nat.cast_le (α:=ℝ)).mpr size |>.trans_eq ?_
  simp only [← compatible_fit,indicator,Function.comp_apply,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]

theorem low_count (g : FixedInput (Fin k) n p) (lo : LowOverlap (Fin k) n p (5*δ))
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        ∀ {t : ℝ}, 0 < t → t ≤ r → ∀ P : StarProfile V E g t,
        ∀ u : Perm (E × Bool) → Finset (Twin.Msg V k n),
          (∀ σ, u σ ⊆ messageFamily φ (typeSet V P.t) σ) →
          permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) ≤
            exp (N*(2*rate k (n+1) p + ε)) := by
  obtain ⟨r,pos,bound⟩ := robust g lo (show 0 < ε/2 by positivity)
  have gap : 2*rate k (n+1) p + ε/2 < 2*rate k (n+1) p + ε := by linarith
  refine ⟨r,pos,?_⟩
  filter_upwards [count (wordPorts (C:=Fin k) (d:=n)) Prod.swap_swap gap,
    eventually_gt_atTop (0:ℕ)] with N pay big
  intro V E _ _ _ _ φ eq t ht tr P u ok
  have h := big.trans_eq eq.symm
  refine (average P h φ u ok).trans (pay φ h _ eq ?_)
  intro x hx
  obtain ⟨a,b,sym,cap⟩ := (mem_filter.mp hx).2
  refine ⟨sym,?_⟩
  have bnd := bound t ht tr (sample x h) (projection P x h _ a) (projection P x h _ b)
    (fun i j => sym (j,i)) (by simpa only [Fintype.card_fin] using cap)
  rw [Fintype.card_fin] at bnd
  exact bnd

end Response.Regular.Low
