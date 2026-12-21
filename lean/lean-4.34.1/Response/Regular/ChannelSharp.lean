module

public import Response.Regular.ChannelSpectrum
@[expose] public section

open Response.ER Response.ER.Profile Real Finset Filter Topology MeasureTheory Response.Regular.Pivot
open scoped Classical
noncomputable section
open Response.Regular.Mesh Response.Regular.Slot
namespace Response.Regular.Channel
variable {k n : ℕ} {p : ℝ} (g : FixedInput (Fin k) n p) (h : 20 ≤ k)
    (room : 2*k ≤ n) (s : 20*n < k^2) (a : endpoint k (3/5) ≤ p)

include g h room s a

theorem admissibility : safe (Fin k) n p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  apply stability g (by simpa) (by simpa)
  rw [Fintype.card_fin]
  have z : 20 ≤ (k:ℝ) := by exact_mod_cast h
  have pos : 0 < (k:ℝ) := by linarith
  rw [endpoint,div_le_iff₀ pos] at a
  calc (k:ℝ)*(1-k*p) ≤ k*((3/5)/(k-1:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) pos.le
       _ ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ (by linarith)]; linarith

set_option maxHeartbeats 800000 in
theorem first_limit
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N m : ι → ℕ} {η : ι → ℝ}
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2) (small : Tendsto η l (𝓝 0))
    (large : Tendsto (fun i => √(N i:ℝ) * η i) l atTop) :
    let P := singlePort (n:=n) (C:=Fin k)
    let L := fun x : GoodWord (Fin k) (n+1) => starLaw p x.val
    Tendsto (fun i => (∑ t ∈ Chart.window P L (N i) (η i), coefficient (m i) (N i) Prod.swap P t) /
      exp (N i*Low.rate k (n+1) p)) l (𝓝 (constant P L (headTable p n))) := by
  intro P L
  have M := Mesh.single g (by rw [Fintype.card_fin]; omega) (by simpa)
  have inv : regular P L (headTable p n) :=
    fun t ht => (admissibility g h room s a t ht).1
  rw [Fintype.card_fin] at M
  exact Slot.local_limit M (by omega) inv hn hm slots small large

set_option maxHeartbeats 800000 in
theorem second_limit {δ : ℝ} (lo : LowOverlap (Fin k) n p (5*δ))
    {b : ℝ} (hb : constant (wordPorts (C:=Fin k) (d:=n)) (pairedLaw p)
      (Low.reference p) < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        ∀ {t : ℝ}, 0 < t → t ≤ r →
        ∀ u : Equiv.Perm (E × Bool) → Finset (Twin.Msg V k n),
          (∀ σ, u σ ⊆ messageFamily φ (Low.inside V k n p t) σ) →
          permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) /
            exp (N*(2*Low.rate k (n+1) p)) ≤ b :=
  Slot.low_limit g lo (by omega) room (admissible g (by omega) (admissibility g h room s a)) hb

end Response.Regular.Channel
