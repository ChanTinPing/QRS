module

public import Response.Cube.Inverse
public import Response.Cube.Machine
@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace Response.Cube
variable {d : ℕ} {τ : ℝ}

def earlyGoal (S : Sampling d) (τ : ℝ) (B : ℕ) (W : Finset (Edge d)) : Objective d where
  yes ω := W ⊆ early ω
  no ω := ¬W ⊆ early ω
  recover _ := True
  paid r := ∃ n ≤ B, ∃ log : Fin n → EarlyRow S,
    (∀ k, (log k).Z.card ≤ B) ∧ r = ∑ k, (log k).realCost τ

def pairGoal (S : Sampling d) (τ : ℝ) (B : ℕ) (o : Vertex d) (I : Finset (Fin d))
    (i j : Fin d) (K : Finset (Edge d)) (Q : Pairs d) : Objective d where
  yes ω := ∀ e ∈ roots o i j, ∃ n, verifies (normalized ω) n e true
  no _ := True
  recover T := ∃ K', K ⊆ K' ∧ K'.card ≤ K.card+B ∧ goodCell o I T K' (insert {i,j} Q)
  paid r := ∃ n ≤ B, ∃ log : Fin n → Scan S o I i j Q,
    (∀ k, ((log k).Z \ K).card ≤ B) ∧ r = ∑ k, (log k).realCost τ

def seeds (S : Sampling d) (G : Objective d) (J : Finset (Edge d))
    (C : Finset (Finset (Edge d))) (L : Finset (Ranking J)) (a q : ℝ) :=
  ∃ y z : Ranking J → ℝ,
    (∑ σ ∈ L, y σ) / L.card = a ∧
    (∑ σ ∈ L, z σ) / L.card ≤ q ∧
    ∀ σ ∈ L, Program S G (transcript J σ C) 0 (y σ) (z σ)

theorem compile_seeds (ht : 0 ≤ τ) (hu : τ ≤ 1) {G : Objective d}
    {J : Finset (Edge d)} {C : Finset (Finset (Edge d))}
    {L : Finset (Ranking J)} {a q : ℝ} (hn : L.Nonempty)
    (h : seeds (clockSampling d τ ht hu) G J C L a q) :
    ∃ t : QueryTree d, admissible t ∧ t.ideal = a ∧ t.overflow ≤ q ∧
      (∀ r, Path (clockSampling d τ ht hu) (rankCell J C L) t r → G.paid r) ∧
      sound G (rankCell J C L) t.real := by
  obtain ⟨y,z,eq,le,prog⟩ := h
  obtain ⟨t,v,id,ov,ok,p⟩ := compile_program ht hu (Program.reveal J C L hn y z prog)
  exact ⟨t,v,id.trans eq,ov.le.trans le,fun r path => by simpa using p r path,ok⟩

def EarlySeeds (S : Sampling d) (τ b q : ℝ) (B : ℕ) :=
  ∀ W : Finset (Edge d), 1 ≤ W.card → W.card ≤ 2 →
    seeds S (earlyGoal S τ B W) W ∅ univ (b^W.card) q

def PairSeeds (S : Sampling d) (o : Vertex d) (I : Finset (Fin d))
    (τ b q : ℝ) (B H : ℕ) :=
  ∀ (K : Finset (Edge d)) (ρ : Ranking K) (C : Finset (Finset (Edge d))) (Q : Pairs d),
    (∀ e ∈ K, (support o I e).card ≤ 3) → eligible I Q → Recorded o I K Q C →
    (∀ ω, transcript K ρ C ω → inactiveStar o I ω) →
    0 < mass S (transcript K ρ C) →
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ({i,j} : Finset (Fin d)) ∉ Q →
      clean o I i j K → charge (charges o I K) i ≤ H → charge (charges o I K) j ≤ H →
        seeds S (pairGoal S τ B o I i j K Q) (K ∪ roots o i j) C
          (extensions ρ (K ∪ roots o i j)) (b^2) q

theorem early_paths (ht : 0 ≤ τ) (hu : τ ≤ 1) {b q : ℝ} {B : ℕ}
    (g : EarlySeeds (clockSampling d τ ht hu) τ b q B) :
    PrefixPaths (clockSampling d τ ht hu) τ b q B := by
  intro W h1 h2
  have hn : (univ : Finset (Ranking W)).Nonempty := ⟨ranking 1 W,mem_univ _⟩
  obtain ⟨t,v,id,ov,p,ok⟩ := compile_seeds ht hu hn (g W h1 h2)
  have eq : rankCell W ∅ univ = query W := by
    funext ω
    simp [rankCell,negative,query]
  rw [eq] at p ok
  refine ⟨t,v,id,ov,p,?_⟩
  intro ω e
  exact ⟨ok.1 ω e,fun h => by_contra fun n => ok.2.1 ω e n h⟩

theorem star_paths (ht : 0 ≤ τ) (hu : τ ≤ 1) {o : Vertex d} {I : Finset (Fin d)}
    {b q : ℝ} {B H : ℕ} (g : PairSeeds (clockSampling d τ ht hu) o I τ b q B H) :
    StarPaths (clockSampling d τ ht hu) o I τ b q B H := by
  intro T K Q good pos i hi j hj ne fresh hk ci cj
  obtain ⟨sup,eligible,late,ρ,C,rfl,rec⟩ := good
  have a := g K ρ C Q sup eligible rec late pos i hi j hj ne fresh hk ci cj
  obtain ⟨t,v,id,ov,p,ok⟩ := compile_seeds ht hu (extensions_nonempty _ _) a
  rw [← positive_refinement] at p ok
  exact ⟨t,v,id,ov,p,fun ω a b => ok.1 ω ⟨a,b⟩,ok.2.2⟩

theorem from_rank_programs (C : ℕ)
    (early : ∀ᶠ d in atTop, EarlySeeds (sampling (exponent C) (exponent_small C) d)
      (windowTime (exponent C) d) (conditionalRoot cavityR (exponent C) d)
      (workTail C (exponent C) d) (work (base d)))
    (pairs : ∀ K : ℝ, 1 ≤ K → ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (star K d),
      PairSeeds (sampling (exponent C) (exponent_small C) d) x I
      (windowTime (exponent C) d) (conditionalRoot cavityR (exponent C) d)
      (workTail C (exponent C) d) (work (base d)) (threshold (base d))) :
    JohnsonPinto := by
  apply from_constructions C
  · filter_upwards [early] with d h
    exact early_paths (time_pos _ _).le (time_small (exponent_small C) d).2 h
  · intro K hk
    filter_upwards [pairs K hk] with d h
    intro x I hi
    exact star_paths (time_pos _ _).le (time_small (exponent_small C) d).2 (h x I hi)

end Response.Cube
