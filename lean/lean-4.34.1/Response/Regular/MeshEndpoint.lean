module

public import Response.Regular.MeshMass
public import Response.Regular.LowFull
@[expose] public section

open Response.ER Response.ER.Profile Real Finset Filter Topology MeasureTheory Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A} {p : X → ℝ}

def amplitude (f : X → Fin (n+1) → A × A) (p : X → ℝ) (H : A → A → ℝ) (o : A) :=
  √(2 / detPair (path f p H o 1))

theorem Model.path_limit {R : ℝ} (model : Model f p H R) (h : Lone H o)
    (inv : RegularPath f p H o)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N m : ι → ℕ} {η : ι → ℝ}
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2) (small : Tendsto η l (𝓝 0))
    (large : Tendsto (fun i => √(N i:ℝ) * η i) l atTop) :
    Tendsto (fun i => (∑ t ∈ Chart.window f p (N i) (η i), coefficient (m i) (N i) Prod.swap f t) /
      exp (N i*R)) l (𝓝 (amplitude f p H o)) := by
  obtain ⟨_,_,_,g,_⟩ := model.data
  obtain ⟨_,⟨B⟩⟩ := model.charts
  have t := model.local_limit B (B.stable_of_path g model.rev h inv) hn hm slots small large
  rw [B.mass g model.rev h inv] at t
  exact t

theorem path_low {k : ℕ} {p δ : ℝ} (g : FixedInput (Fin k) n p)
    (lo : LowOverlap (Fin k) n p (5*δ)) (size : 3 ≤ k) (room : 2*k ≤ n)
    (inv : RegularPath (wordPorts (C:=Fin k) (d:=n)) (pairedLaw p) (Low.reference p) (none,none))
    {a : ℝ} (h : amplitude (wordPorts (C:=Fin k) (d:=n)) (pairedLaw p)
      (Low.reference p) (none,none) < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        ∀ {t : ℝ}, 0 < t → t ≤ r →
        ∀ u : Equiv.Perm (E × Bool) → Finset (Twin.Msg V k n),
          (∀ σ, u σ ⊆ messageFamily φ (Low.inside V k n p t) σ) →
          permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) /
            exp (N*(2*Low.rate k (n+1) p)) ≤ a := by
  have model := double g (by simpa) (by simpa)
  obtain ⟨_,⟨B⟩⟩ := model.charts
  refine Low.sharp_low g lo size room B
    (B.stable_of_path (double_base g) model.rev (double_lone g) inv) ?_
  unfold Low.mass
  rw [B.mass (double_base g) model.rev (double_lone g) inv]
  exact h

end Response.Regular.Mesh
