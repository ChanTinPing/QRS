module

public import Response.Cube.EarlyScan
@[expose] public section

noncomputable section
open Filter Finset
namespace Response.Cube
variable {d : ℕ}

def PrefixPaths (S : Sampling d) (τ b q : ℝ) (B : ℕ) : Prop :=
  ∀ W : Finset (Edge d), 1 ≤ W.card → W.card ≤ 2 →
    ∃ t : QueryTree d, admissible t ∧ t.ideal = b^W.card ∧ t.overflow ≤ q ∧
      (∀ r, Path S (query W) t r → ∃ n ≤ B, ∃ log : Fin n → EarlyRow S,
        (∀ k, (log k).Z.card ≤ B) ∧ r = ∑ k, (log k).realCost τ) ∧
      ∀ ω, query W ω → (t.real ω ↔ W ⊆ early ω)

def StarPaths (S : Sampling d) (o : Vertex d) (I : Finset (Fin d))
    (τ b q : ℝ) (B H : ℕ) : Prop :=
  ∀ T K Q, goodCell o I T K Q → 0 < mass S T →
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ({i,j} : Finset (Fin d)) ∉ Q →
    clean o I i j K → charge (charges o I K) i ≤ H → charge (charges o I K) j ≤ H →
    ∃ t : QueryTree d, admissible t ∧ t.ideal = b^2 ∧ t.overflow ≤ q ∧
      (∀ r, Path S (positiveCell T o i j) t r →
        ∃ n ≤ B, ∃ log : Fin n → Scan S o I i j Q,
          (∀ k, ((log k).Z \ K).card ≤ B) ∧ r = ∑ k, (log k).realCost τ) ∧
      (∀ ω, T ω → activated o i j ω → t.real ω →
        ∀ e ∈ roots o i j, ∃ n, verifies (normalized ω) n e true) ∧
      Refinement (fun A => ∃ K', K ⊆ K' ∧ K'.card ≤ K.card+B ∧
        goodCell o I A K' (insert {i,j} Q))
        (fun ω => positiveCell T o i j ω ∧ ¬t.real ω)

variable {τ b q δ : ℝ} {B H : ℕ}

theorem early_trees_of_paths (ht : 0 < τ) (hu : τ ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hd : 0 ≤ δ)
    (logs : PrefixPaths (clockSampling d τ ht.le hu) τ b q B)
    (fee : B * rowCost d 0 B τ + q ≤ δ * b^2) :
    EarlyTrees (clockSampling d τ ht.le hu) b δ := by
  intro W h1 h2
  obtain ⟨t,valid,id,ov,records,answer⟩ := logs W h1 h2
  refine ⟨t,_,early_budget ht hu valid records,id,?_,answer⟩
  exact (add_le_add le_rfl ov).trans (fee.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb hb' h2) hd))

theorem pair_trees_of_paths (ht : 0 < τ) (hu : τ ≤ 1) {o : Vertex d} {I : Finset (Fin d)}
    (logs : StarPaths (clockSampling d τ ht.le hu) o I τ b q B H)
    (fee : B * rowCost d I.card (2*H+B) τ + q ≤ b^2/4) :
    PairQueries (clockSampling d τ ht.le hu) o I b B H := by
  intro T K Q good pos i hi j hj ne fresh hk ci cj
  obtain ⟨t,valid,id,ov,records,cert,update⟩ := logs T K Q good pos i hi j hj ne fresh hk ci cj
  exact ⟨t,_,budget_from_scans ht hu hi hj good.2.1 fresh ci cj valid records,id,
    (add_le_add le_rfl ov).trans fee,cert,update⟩

theorem prefix_fee (ht : 0 < τ) (t : ℕ) (B H : ℕ) :
    rowCost d 0 B τ ≤ rowCost d t (2*H+B) τ := by
  unfold rowCost
  gcongr <;> omega

/-- A conditional reduction using path records and an ideal overflow
bound. The existence of these logged trees remains to be established. -/
theorem from_scans {c C : ℝ} (hc : 0 < c) (hC : c < C)
    (t L N B H : ℕ → ℕ) (τ b δ q : ℕ → ℝ)
    (ht : ∀ d, 0 < τ d) (hu : ∀ d, τ d ≤ 1)
    (hr : ∀ᶠ d in atTop, 0 ≤ b d ∧ b d ≤ 1 ∧ 0 ≤ δ d ∧ δ d ≤ 1/4)
    (small : ∀ᶠ d in atTop, 4*(H d:ℝ)*τ d ≤ 1/4)
    (hn : ∀ᶠ d in atTop, 2 * (L d:ℝ) * τ d ^ 2 ≤ N d)
    (hμ : ∀ᶠ d in atTop, (2:ℝ)^d ≤ edges d * (τ d * b d))
    (ha : ∀ᶠ d in atTop, c * scale d ≤ edges d * (τ d * b d) / 2)
    (hb : ∀ᶠ d in atTop,
      2*(edges d * (τ d * b d)) + (2:ℝ)^d * t d + edges d * (τ d * b d) ≤ C * scale d)
    (he : ∀ᶠ d in atTop, PrefixPaths (clockSampling d (τ d) (ht d).le (hu d)) (τ d) (b d) (q d) (B d))
    (hcap : ∀ᶠ d in atTop, L d + B d*N d*3 + (B d*N d*3 / (H d+1)) * t d < (t d).choose 2)
    (hs : ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (t d),
      StarPaths (clockSampling d (τ d) (ht d).le (hu d)) x I (τ d) (b d) (q d) (B d) (H d))
    (budget : ∀ᶠ d in atTop,
      B d * rowCost d (t d) (2*H d+B d) (τ d) + q d ≤ δ d * (b d)^2)
    (hδ : Tendsto δ atTop (nhds 0))
    (h1 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ L d*((τ d*b d)^2/2))
    (h2 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*L d*τ d^2) :
    JohnsonPinto := by
  apply from_query_trees hc hC t L N B H τ b δ ht hu _ small hn hμ ha hb _ hcap _ hδ h1 h2
  · filter_upwards [hr] with d h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · filter_upwards [he,hr,budget] with d logs h fee
    apply early_trees_of_paths (ht d) (hu d) h.1 h.2.1 h.2.2.1 logs
    exact le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (prefix_fee (ht d) (t d) (B d) (H d)) (by positivity)) _) fee
  · filter_upwards [hs,hr,budget] with d logs h fee
    intro x I hi
    apply pair_trees_of_paths (ht d) (hu d) (logs x I hi)
    rw [(mem_powersetCard.mp hi).2]
    exact fee.trans (by nlinarith [mul_le_mul_of_nonneg_right h.2.2.2 (sq_nonneg (b d))])

end Response.Cube
