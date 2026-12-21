module

public import Response.Cube.Assembly
public import Response.Cube.Entropy
public import Response.Cube.Trials
public import Response.Cube.Moments
@[expose] public section

noncomputable section
open Filter
namespace Response.Cube

/-- For each edge, the real evaluation conditional on activity is
compared to a tree root. For each pair the ideal evaluation uses two
independent roots. The budget includes cap overrun. -/
def EarlyComparisons {d : ℕ} (S : Sampling d) (τ b δ : ℝ) : Prop :=
  (∀ e, ∃ x r z, S.E (one e) = τ*x ∧ Comparison x b r z ∧ r+z ≤ δ*b) ∧
  (∀ e f, e ≠ f → ∃ x r z, S.E (two e f) = τ^2*x ∧
    Comparison x (b^2) r z ∧ r+z ≤ δ*b^2)

theorem comparison_moments {d : ℕ} {S : Sampling d} {τ b δ : ℝ}
    (ht : 0 ≤ τ) (h : EarlyComparisons S τ b δ) :
    (∀ e, τ*b*(1-δ) ≤ S.E (one e)) ∧
    (∀ e f, e ≠ f → S.E (two e f) ≤ (τ*b)^2*(1+δ)) := by
  constructor
  · intro e
    obtain ⟨x,r,z,eq,hx,hr⟩ := h.1 e
    obtain ⟨l,_⟩ := abs_le.mp (comparison_bounds hx).2.2.2.2.2
    rw [eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  · intro e f ne
    obtain ⟨x,r,z,eq,hx,hr⟩ := h.2 e f ne
    obtain ⟨_,u⟩ := abs_le.mp (comparison_bounds hx).2.2.2.2.2
    rw [eq,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Conditional reduction. Constructing the comparisons and real
searches, and checking their scales, are outstanding obligations. -/
theorem from_searches {c C : ℝ} (hc : 0 < c) (hC : c < C)
    (S : ∀ d, Sampling d) (t L N : ℕ → ℕ) (τ b δ : ℕ → ℝ)
    (ht : ∀ᶠ d in atTop, 0 ≤ τ d ∧ τ d ≤ 1 ∧ 0 ≤ b d ∧ b d ≤ 1 ∧ 0 ≤ δ d)
    (hn : ∀ᶠ d in atTop, 2 * (L d:ℝ) * τ d ^ 2 ≤ N d)
    (hμ : ∀ᶠ d in atTop, (2:ℝ)^d ≤ edges d * (τ d * b d))
    (ha : ∀ᶠ d in atTop, c * scale d ≤ edges d * (τ d * b d) / 2)
    (hb : ∀ᶠ d in atTop,
      2*(edges d * (τ d * b d)) + (2:ℝ)^d * t d + edges d * (τ d * b d) ≤ C * scale d)
    (he : ∀ᶠ d in atTop, EarlyComparisons (S d) (τ d) (b d) (δ d))
    (hs : ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (t d),
      Search (S d) (miss x I) (τ d) (b d) (N d) (L d) 0 (inactiveStar x I))
    (hδ : Tendsto δ atTop (nhds 0))
    (h1 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ L d*((τ d*b d)^2/2))
    (h2 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*L d*τ d^2) :
    JohnsonPinto := by
  have hp : ∀ᶠ d in atTop, 0 < edges d * (τ d * b d) := by
    filter_upwards [hμ] with d hm
    exact lt_of_lt_of_le (by positivity) hm
  obtain ⟨hdiag,hl⟩ := entropy_limits t L τ b (fun d => edges d * (τ d * b d)) hμ h1 h2
  apply terminal_limit hc hC S t (fun d => edges d * (τ d * b d))
    (fun d => tail (L d) (τ d) (b d)) hp ha hb _ _ hl
  · filter_upwards [ht,hn,hs] with d h hd hsearch
    intro x I hi
    exact miss_bound h.1 h.2.1 h.2.2.1 h.2.2.2.1 hd (hsearch x I hi)
  · apply risk_limit S (fun d => τ d * b d) δ _ hp _ _ hδ hdiag
    · filter_upwards [ht] with d h
      exact h.2.2.2.2
    · filter_upwards [ht,he] with d h h'
      exact (comparison_moments h.1 h').1
    · filter_upwards [ht,he] with d h h'
      exact (comparison_moments h.1 h').2

/-- A one-trial formulation. No search tree or tail estimate is
assumed. The score and work bounds for that trial still require
construction of the actual query comparison. -/
theorem from_local {c C : ℝ} (hc : 0 < c) (hC : c < C)
    (S : ∀ d, Sampling d) (t L N B H : ℕ → ℕ) (τ b δ : ℕ → ℝ)
    (ht : ∀ᶠ d in atTop, 0 ≤ τ d ∧ τ d ≤ 1 ∧ 0 ≤ b d ∧ b d ≤ 1 ∧ 0 ≤ δ d)
    (hn : ∀ᶠ d in atTop, 2 * (L d:ℝ) * τ d ^ 2 ≤ N d)
    (hμ : ∀ᶠ d in atTop, (2:ℝ)^d ≤ edges d * (τ d * b d))
    (ha : ∀ᶠ d in atTop, c * scale d ≤ edges d * (τ d * b d) / 2)
    (hb : ∀ᶠ d in atTop,
      2*(edges d * (τ d * b d)) + (2:ℝ)^d * t d + edges d * (τ d * b d) ≤ C * scale d)
    (he : ∀ᶠ d in atTop, EarlyComparisons (S d) (τ d) (b d) (δ d))
    (hcap : ∀ᶠ d in atTop, L d + B d*N d*3 + (B d*N d*3 / (H d+1)) * t d < (t d).choose 2)
    (hs : ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (t d), ∃ J : Invariant d,
      J (inactiveStar x I) ∅ ∅ ∧
      (∀ T K Q, J T K Q → ∀ e ∈ K, (support x I e).card ≤ 3) ∧
      LocalStep (S d) x I (τ d) (b d) (B d) (H d) J)
    (hδ : Tendsto δ atTop (nhds 0))
    (h1 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ L d*((τ d*b d)^2/2))
    (h2 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*L d*τ d^2) :
    JohnsonPinto := by
  apply from_searches hc hC S t L N τ b δ ht hn hμ ha hb he _ hδ h1 h2
  filter_upwards [hs,hcap] with d h c
  intro x I hi
  obtain ⟨J,initial,sup,step⟩ := h x I hi
  apply search_of_local initial sup step
  rw [(Finset.mem_powersetCard.mp hi).2]
  exact c

end Response.Cube
