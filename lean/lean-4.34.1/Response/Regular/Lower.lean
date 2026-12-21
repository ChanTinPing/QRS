module

public import Response.Regular.Conditioning
public import Response.Regular.Distribution
public import Response.Regular.Forest
@[expose] public section

open Filter SimpleGraph Real
open scoped Classical
noncomputable section
namespace Response.Regular

def uniform (d n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  if G ∈ sample d n then ((sample d n).card : ℝ)⁻¹ else 0

theorem unif_nonneg (d n : ℕ) (G : SimpleGraph (Fin n)) : 0 ≤ uniform d n G := by
  unfold uniform
  split <;> positivity

theorem unif_sum (d n : ℕ) :
    (∑ G, uniform d n G) = ((sample d n).card : ℝ) * ((sample d n).card : ℝ)⁻¹ := by
  simp [uniform]

theorem unif_cdf (d k n : ℕ) :
    cdf d k n = ∑ G, if G.Colorable k then uniform d n G else 0 := by
  unfold cdf uniform
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
  congr 3
  ext
  simp [and_comm]

theorem regular_lower (d k : ℕ)
    (Y : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (X : (m n : ℕ) → SimpleGraph (Fin n) → Fin m → ℕ)
    (sound : ∀ n G, G ∈ sample d n → Y n G ≠ 0 →
      ∃ M : Fin n → Fin n → Option (Fin k), Valid G M ∧ (residual G M).IsAcyclic)
    {r a : ℕ → ℝ} {V κ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hk : 0 < κ) (ha : ∀ i, κ ≤ a i)
    (sum : HasSum (fun i => r i * (a i-1)^2) V)
    (base : ∀ m x, Tendsto (fun n => cell (uniform d n) (X m n) x) (admissible d)
      (nhds (atom (firstN r m) x)))
    (bias : ∀ m x, Tendsto (fun n => biased (uniform d n) (Y n) (X m n) x) (admissible d)
      (nhds (atom (fun i => firstN r m i*firstN a m i) x)))
    (upper : ∀ u > exp V, ∀ᶠ n in admissible d, second (uniform d n) (Y n) < u) :
    Tendsto (cdf d k) (admissible d) (nhds 1) := by
  have norm : ∀ᶠ n in admissible d, ∑ G, uniform d n G = 1 := by
    have h := base 0 (fun _ => 0)
    have lim : Tendsto (fun n => ∑ G, uniform d n G) (admissible d) (nhds 1) := by
      simpa [atom,cell,Subsingleton.elim (X 0 _ _) (fun _ => 0)] using h
    filter_upwards [lim.eventually (lt_mem_nhds zero_lt_one)] with n hn
    rw [unif_sum] at hn ⊢
    exact mul_inv_cancel₀ (left_ne_zero_of_mul hn.ne')
  have lim := simple_conditioning (uniform d) Y X (unif_nonneg d) norm hr hk ha sum base bias upper
  have left : Tendsto (fun n => 1 - zeroProb (uniform d n) (Y n)) (admissible d) (nhds 1) := by
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' left tendsto_const_nhds ?_ ?_
  · filter_upwards [norm] with n hn
    rw [← hn,unif_cdf,zeroProb,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro G _
    have hx := unif_nonneg d n G
    by_cases reg : G ∈ sample d n
    · by_cases z : Y n G = 0
      · simp [z]; split <;> simp [hx]
      · obtain ⟨M,hm,hf⟩ := sound n G reg z
        simp [z,colorable hm hf]
    · simp [uniform,reg]
  · filter_upwards [norm] with n hn
    rw [← hn,unif_cdf]
    apply Finset.sum_le_sum
    intro G _
    split
    · exact le_rfl
    · exact unif_nonneg _ _ _

end Response.Regular
