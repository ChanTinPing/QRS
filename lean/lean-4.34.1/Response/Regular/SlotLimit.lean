module

public import Response.Regular.SlotPath
@[expose] public section

open Response.ER Response.ER.Profile Real Finset Filter Topology MeasureTheory Response.Regular.Pivot
open scoped Classical
noncomputable section
open Response.Regular.Mesh
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A} {p : X → ℝ}

theorem local_limit {R : ℝ} (model : Model f p H R) (d : 0 < n)
    (inv : regular f p H)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N m : ι → ℕ} {η : ι → ℝ}
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2) (small : Tendsto η l (𝓝 0))
    (large : Tendsto (fun i => √(N i:ℝ) * η i) l atTop) :
    Tendsto (fun i => (∑ t ∈ Chart.window f p (N i) (η i), coefficient (m i) (N i) Prod.swap f t) /
      exp (N i*R)) l (𝓝 (constant f p H)) := by
  obtain ⟨_,_,_,g,_⟩ := model.data
  obtain ⟨o,h⟩ := model.lone
  rw [← constant_eq g model.rev h d inv]
  exact model.path_limit h (regular_path g model.rev h d inv) hn hm slots small large

theorem low_limit {k : ℕ} {p δ : ℝ} (g : FixedInput (Fin k) n p)
    (lo : LowOverlap (Fin k) n p (5*δ)) (size : 3 ≤ k) (room : 2*k ≤ n)
    (inv : regular (wordPorts (C:=Fin k) (d:=n)) (pairedLaw p) (Low.reference p))
    {a : ℝ} (h : constant (wordPorts (C:=Fin k) (d:=n)) (pairedLaw p)
      (Low.reference p) < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        ∀ {t : ℝ}, 0 < t → t ≤ r →
        ∀ u : Equiv.Perm (E × Bool) → Finset (Twin.Msg V k n),
          (∀ σ, u σ ⊆ messageFamily φ (Low.inside V k n p t) σ) →
          permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) /
            exp (N*(2*Low.rate k (n+1) p)) ≤ a := by
  have model := double g (by simpa) (by simpa)
  have hn : 0 < n := by omega
  have inv' := regular_path (double_base g) model.rev (double_lone g) hn inv
  refine Mesh.path_low g lo size room inv' ?_
  rw [constant_eq (double_base g) model.rev (double_lone g) hn inv]
  exact h

end Response.Regular.Slot
