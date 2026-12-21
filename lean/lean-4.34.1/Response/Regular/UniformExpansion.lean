module

public import Response.Regular.SupportInputs
@[expose] public section

open Finset Real Filter Topology Response.ER.Warning
noncomputable section
namespace Response.Regular

def exposurePrice (k d N : ℕ) := 100*(k:ℝ)^2 / (d*N)

theorem uniform_expansion (C : ℝ) {δ : ℝ} (hδ : δ ≤ 1/1000000) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ {Ω S V : Type} [Fintype V] [DecidableEq V] (t : Finset Ω) (μ : Ω → ℝ)
        (G : Ω → Net S V) (T : Ω → V × Fin (n+1) ≃ S)
        (m : Ω → S → Option (Fin k)) (h : Ω → V → Option (Fin k)) (J : ℝ),
        0 < Fintype.card V → 0 ≤ J → (∀ ω ∈ t, 0 ≤ μ ω) →
        (∀ ω ∈ t, ∀ y, (G ω).src (T ω y) = y.1) →
        (∀ ω ∈ t, (G ω).Valid (m ω) (h ω)) →
        TypicalTapes t μ G T m p J (exposurePrice k (n+1) (Fintype.card V)) →
        ∀ r : ℕ, eventWeight t μ
        (fun ω => ¬ NoLargeChanges (G ω) (m ω) (h ω) k δ r) ≤ J*((1/2:ℝ)^r * 2) := by
  filter_upwards [uniform_scale_data C,eventually_ge_atTop 6,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (C+1)),
    (log_grows (r:=fun k : ℕ => k) tendsto_id).eventually
      (eventually_ge_atTop (32*exp 2*30000^2))] with k g hk ck large
  intro n p win i Ω S V _ _ t μ G T m h J hn hj nn ht valid typ r
  have h6 : 6 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < (k:ℝ) := by linarith only [h6]
  have data := g n p win i
  obtain ⟨hp,u,q,hz,cap,star⟩ := support_inputs h6 i data
  have dmax : ((n+1:ℕ):ℝ) ≤ 3*k*log k := by
    have l : 4 ≤ log k := by simpa only [Fintype.card_fin] using data.1
    push_cast
    linarith only [l,(abs_le.mp win).2,mul_le_mul_of_nonneg_right ck
      (show 0 ≤ log k by linarith only [l])]
  have Q : 0 < exposurePrice k (n+1) (Fintype.card V) := by unfold exposurePrice; positivity
  have target :
      2 * ((6/(k:ℝ))^2 * exposurePrice k (n+1) (Fintype.card V)) *
        ((n+1:ℕ):ℝ)^2 * Fintype.card V ≤ 30000 * k * log k := by
    have eq : 2 * ((6/(k:ℝ))^2 * exposurePrice k (n+1) (Fintype.card V)) *
        ((n+1:ℕ):ℝ)^2 * Fintype.card V = 7200*((n+1:ℕ):ℝ) := by
      unfold exposurePrice
      field_simp
      <;> ring
    linarith only [eq,dmax,Nat.cast_nonneg (α:=ℝ) (n+1)]
  have one : 1 ≤ (k:ℝ) := by linarith only [h6]
  have pay : 8/(k:ℝ)^3 * k^3 ≤ 30000 := by
    rw [div_mul_cancel₀ _ (by positivity)]
    norm_num
  simpa only [Fintype.card_fin] using
    expansion_bound (h:=h) (δ:=δ) T nn ht valid hp
      (by simpa only [Fintype.card_fin] using u) q
      (by simpa only [Fintype.card_fin] using hz)
      (R:=6/(k:ℝ)) (by simpa only [Fintype.card_fin] using cap)
      (B:=8/(k:ℝ)^3) (by simpa only [Fintype.card_fin] using star)
      (by positivity) Q hj (A:=30000) (by norm_num) (by positivity)
      (by simpa only [Fintype.card_fin] using one) (by linarith only [hδ])
      (by simpa only [Fintype.card_fin] using pay)
      (by simpa only [Fintype.card_fin] using target)
      (by simpa only [Fintype.card_fin] using large) typ r

end Response.Regular
