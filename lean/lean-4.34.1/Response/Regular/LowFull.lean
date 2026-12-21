module

public import Response.Regular.LowBroad
public import Response.Regular.LowCount
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {k n : ℕ} {p t δ : ℝ} {g : FixedInput (Fin k) n p}

theorem sharp_low {r : ℕ} (g : FixedInput (Fin k) n p)
    (lo : LowOverlap (Fin k) n p (5*δ)) (size : 3 ≤ k) (room : 2*k ≤ n)
    (B : Mesh.Chart r (wordPorts (C:=Fin k) (d:=n)) (reference p))
    (stable : B.Stable (pairedLaw p)) {A : ℝ} (h : mass B < A) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        ∀ {t : ℝ}, 0 < t → t ≤ r →
        ∀ u : Perm (E × Bool) → Finset (Twin.Msg V k n),
          (∀ σ, u σ ⊆ messageFamily φ (inside V k n p t) σ) →
          permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) /
            exp (N*(2*rate k (n+1) p)) ≤ A := by
  obtain ⟨r,pos,bound⟩ := sharp g lo (by simpa) (by simpa) B stable h
  refine ⟨r,pos,?_⟩
  filter_upwards [bound,eventually_gt_atTop (0:ℕ)] with N pay big
  intro V E _ _ _ _ φ eq t ht tr u ok
  have slots := (Fintype.card_congr φ).symm
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,eq] at slots
  have hn := big.trans_eq eq.symm
  refine (div_le_div_of_nonneg_right (broad_average (δ:=δ) g t hn φ u ok)
    (exp_pos _).le).trans ?_
  simpa only [Fintype.card_fin] using
    pay _ slots t ht tr φ hn (allLow (k:=k) (n:=n) p t hn δ) eq rfl
      (fun x hx => (mem_filter.mp hx).2)

end Response.Regular.Low
