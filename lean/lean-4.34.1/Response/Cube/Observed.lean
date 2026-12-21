module

public import Response.Cube.Scan
public import Response.Cube.History
public import Response.Cube.Reduction
@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace Response.Cube

variable {d : ℕ} {τ b δ : ℝ}

def goodCell (o : Vertex d) (I : Finset (Fin d)) : Invariant d :=
  fun T K Q => (∀ e ∈ K, (support o I e).card ≤ 3) ∧
    eligible I Q ∧ (∀ ω, T ω → inactiveStar o I ω) ∧
    ∃ ρ C, T = transcript K ρ C ∧ Recorded o I K Q C

def positiveCell (T : Region d) (o : Vertex d) (i j : Fin d) : Region d :=
  fun ω => T ω ∧ activated o i j ω

/-- Only the query after a positive activation requires construction.
There is no input about the full search, or its failure probability. -/
def PairQueries (S : Sampling d) (o : Vertex d) (I : Finset (Fin d))
    (b : ℝ) (B H : ℕ) : Prop :=
  ∀ T K Q, goodCell o I T K Q → 0 < mass S T →
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ({i,j} : Finset (Fin d)) ∉ Q →
    clean o I i j K → charge (charges o I K) i ≤ H → charge (charges o I K) j ≤ H →
    ∃ (t : QueryTree d) (r : ℝ),
      Budget S (positiveCell T o i j) t r ∧ t.ideal = b^2 ∧ r+t.overflow ≤ b^2/4 ∧
      (∀ ω, T ω → activated o i j ω → t.real ω →
        ∀ e ∈ roots o i j, ∃ n, verifies (normalized ω) n e true) ∧
      Refinement (fun A => ∃ K', K ⊆ K' ∧ K'.card ≤ K.card+B ∧
        goodCell o I A K' (insert {i,j} Q))
        (fun ω => positiveCell T o i j ω ∧ ¬t.real ω)

theorem step_of_queries (ht : 0 < τ) (hu : τ ≤ 1)
    {o : Vertex d} {I : Finset (Fin d)} {B H : ℕ} (small : 4*(H:ℝ)*τ ≤ 1/4)
    (pq : PairQueries (clockSampling d τ ht.le hu) o I b B H) :
    LocalStep (clockSampling d τ ht.le hu) o I τ b B H (goodCell o I) := by
  intro T K Q good pos i hi j hj ne fresh hk ci cj
  obtain ⟨t,r,budget,id,err,cert,active⟩ := pq T K Q good pos i hi j hj ne fresh hk ci cj
  obtain ⟨x,real,cmp⟩ := budget_comparison budget
  rw [id] at cmp
  obtain ⟨sup,hQ,late,ρ,C,rfl,rec⟩ := good
  obtain ⟨a,root,eq⟩ := observed_root ht hu pos hi hj ne rec fresh hk ci cj small cmp err
  refine ⟨t.real,a,a*x,root,eq,?_,cert,?_,active⟩
  · unfold loss positiveCell at real
    unfold loss at eq
    rw [real,eq,mul_assoc]
  · refine ⟨sup,?_,fun ω h => late ω h.1,ρ,insert (roots o i j) C,failure_transcript _ _ _ _,record_failure rec i j⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|hq
    · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,hj],by simp [ne]⟩
    · exact hQ p hq

theorem active_mass (ht : 0 ≤ τ) (hu : τ ≤ 1) (W : Finset (Edge d)) :
    mass (clockSampling d τ ht hu) (query W) = τ^W.card := by
  let F : Event (Edge d) := fun _ => True
  have law : Bits τ univ (clockBits d τ) := active_bits d τ ht hu
  have h := (cylinder law ht hu W (subset_univ _) F
    (fun _ _ _ _ => trivial)).2 (fun _ _ _ _ => trivial)
  have eq : demand W F = fun A => W ⊆ A := by funext A; simp [demand,F]
  rw [eq] at h
  have u : clockBits d τ F = 1 := by
    unfold clockBits
    simp only [F,ite_true]
    exact (clockSampling d τ ht hu).unit
  rw [u,mul_one] at h
  rw [← h]
  change average d τ _ = average d τ _
  congr 1

def EarlyTrees (S : Sampling d) (b δ : ℝ) : Prop :=
  ∀ W : Finset (Edge d), 1 ≤ W.card → W.card ≤ 2 →
    ∃ (t : QueryTree d) (r : ℝ), Budget S (query W) t r ∧
      t.ideal = b^W.card ∧ r+t.overflow ≤ δ*b^W.card ∧
      ∀ ω, query W ω → (t.real ω ↔ W ⊆ early ω)

theorem early_from_trees (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (trees : EarlyTrees (clockSampling d τ ht hu) b δ) :
    EarlyComparisons (clockSampling d τ ht hu) τ b δ := by
  let S := clockSampling d τ ht hu
  have aux : ∀ W : Finset (Edge d), 1 ≤ W.card → W.card ≤ 2 →
      ∃ x r z, mass S (fun ω => W ⊆ early ω) = τ^W.card * x ∧
        Comparison x (b^W.card) r z ∧ r+z ≤ δ*b^W.card := by
    intro W l u
    obtain ⟨t,r,budget,id,err,eval⟩ := trees W l u
    obtain ⟨x,eq,cmp⟩ := budget_comparison budget
    rw [id] at cmp
    have e : (fun ω => query W ω ∧ t.real ω) = fun ω => W ⊆ early ω := by
      funext ω
      apply propext
      constructor
      · exact fun h => (eval ω h.1).mp h.2
      · intro h
        have a : query W ω := h.trans inter_subset_right
        exact ⟨a,(eval ω a).mpr h⟩
    unfold loss at eq
    rw [e,active_mass] at eq
    exact ⟨x,r,_,eq,cmp,err⟩
  constructor
  · intro e
    obtain ⟨x,r,z,eq,c,err⟩ := aux {e} (by simp) (by simp)
    rw [card_singleton,pow_one] at c err eq
    refine ⟨x,r,z,?_,c,err⟩
    rw [← eq]
    unfold mass
    congr 1
    funext ω
    simp [one]
  · intro e f ne
    have size : ({e,f} : Finset (Edge d)).card = 2 := by simp [ne]
    obtain ⟨x,r,z,eq,c,err⟩ := aux {e,f} (by omega) size.le
    rw [size] at c err eq
    refine ⟨x,r,z,?_,c,err⟩
    rw [← eq]
    unfold mass
    congr 1
    funext ω
    by_cases he : e ∈ early ω <;> simp [two,one,insert_subset_iff,he]

/-- Remaining inputs concern only individual query trees and scalar
parameters. The probability space is the concrete permutation cutoff. -/
theorem from_query_trees {c C : ℝ} (hc : 0 < c) (hC : c < C)
    (t L N B H : ℕ → ℕ) (τ b δ : ℕ → ℝ)
    (ht : ∀ d, 0 < τ d) (hu : ∀ d, τ d ≤ 1)
    (hr : ∀ᶠ d in atTop, 0 ≤ b d ∧ b d ≤ 1 ∧ 0 ≤ δ d)
    (small : ∀ᶠ d in atTop, 4*(H d:ℝ)*τ d ≤ 1/4)
    (hn : ∀ᶠ d in atTop, 2 * (L d:ℝ) * τ d ^ 2 ≤ N d)
    (hμ : ∀ᶠ d in atTop, (2:ℝ)^d ≤ edges d * (τ d * b d))
    (ha : ∀ᶠ d in atTop, c * scale d ≤ edges d * (τ d * b d) / 2)
    (hb : ∀ᶠ d in atTop,
      2*(edges d * (τ d * b d)) + (2:ℝ)^d * t d + edges d * (τ d * b d) ≤ C * scale d)
    (he : ∀ᶠ d in atTop, EarlyTrees (clockSampling d (τ d) (ht d).le (hu d)) (b d) (δ d))
    (hcap : ∀ᶠ d in atTop, L d + B d*N d*3 + (B d*N d*3 / (H d+1)) * t d < (t d).choose 2)
    (hs : ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (t d),
      PairQueries (clockSampling d (τ d) (ht d).le (hu d)) x I (b d) (B d) (H d))
    (hδ : Tendsto δ atTop (nhds 0))
    (h1 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ L d*((τ d*b d)^2/2))
    (h2 : ∀ᶠ d in atTop, ((t d:ℝ)+2)*Real.log d ≤ (2*Real.log 2-1)*L d*τ d^2) :
    JohnsonPinto := by
  let S := fun d => clockSampling d (τ d) (ht d).le (hu d)
  apply from_local hc hC S t L N B H τ b δ _ hn hμ ha hb _ hcap _ hδ h1 h2
  · filter_upwards [hr] with d h
    exact ⟨(ht d).le, hu d, h⟩
  · filter_upwards [he] with d h
    exact early_from_trees (ht d).le (hu d) h
  · filter_upwards [hs,small] with d h sm
    intro x I hi
    refine ⟨goodCell x I,?_,fun _ _ _ g => g.1,step_of_queries (ht d) (hu d) sm (h x I hi)⟩
    exact ⟨by simp,by simp [eligible],fun _ h => h,_,_,initial_transcript x I,initial_recorded x I⟩

end Response.Cube
