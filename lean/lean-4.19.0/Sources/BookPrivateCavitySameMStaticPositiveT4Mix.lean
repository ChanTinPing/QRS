module


public import BookPrivateCavitySameMStaticPositiveT4SeedLower
public import BookSingleSurvivalGlobalRankLaw
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation AnnealFixed RankPermutation GlobalRankLaw
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def t4SeedHit (F : Finset Edge) (G : Graph) : Bool := decide (F⊆G.toFinset)

def t4SuffixProbability (T : Finset Offer) (F : Finset Edge) (G : Graph) : ℝ :=
  prob (suffixLaw T G) (fun w=>t4SeedHit F (suffixTerminal T G w))

theorem t4SeedHit_spec (F : Finset Edge) (G : Graph) :
    t4SeedHit F G=true ↔ F⊆G.toFinset := by simp [t4SeedHit]

theorem t4SuffixProbability_bounds (T : Finset Offer) (F : Finset Edge) (G : Graph) :
    0≤t4SuffixProbability T F G ∧ t4SuffixProbability T F G≤1 := by
  constructor
  · unfold t4SuffixProbability prob
    apply Finset.sum_nonneg
    intro w hw
    apply mul_nonneg ((suffixLaw T G).weight_nonneg w hw)
    cases h : t4SeedHit F (suffixTerminal T G w) <;> simp [bit,h]
  · calc
      _ ≤ ∑ w∈(suffixLaw T G).outcomes,(suffixLaw T G).weight w := by
        unfold t4SuffixProbability prob
        apply Finset.sum_le_sum
        intro w hw
        cases h : t4SeedHit F (suffixTerminal T G w)
        · simpa [bit,h] using (suffixLaw T G).weight_nonneg w hw
        · simp [bit,h]
      _ = 1 := (suffixLaw T G).total

theorem t4SuffixProbability_zero_of_missing (T : Finset Offer) (F : Finset Edge) (G : Graph)
    (h : ¬F⊆G.toFinset) : t4SuffixProbability T F G=0 := by
  unfold t4SuffixProbability prob
  apply Finset.sum_eq_zero
  intro w _
  have h' : t4SeedHit F (suffixTerminal T G w)=false := by
    apply Bool.eq_false_iff.mpr
    intro hPos
    apply h
    intro e he
    have ht := (t4SeedHit_spec F _).mp hPos he
    exact List.mem_toFinset.mpr (mem_of_mem_scan _ _ (List.mem_toFinset.mp ht))
  simp [bit,h']

theorem t4_mix_guard_gap (T : Finset Offer) (F : Finset Edge) (good : ℕ→Graph→Prop)
    (steps i : ℕ) (g : Graph) :
    let m := prob (mixedLaw T steps g) (fun x=>t4SeedHit F (suffixTerminal T (host g x.1) x.2))
    let P := prefixValue T good (t4SuffixProbability T F) steps i g
    P≤m ∧ m≤P+(1-guardedSeedSurvival T ∅ good steps i g) := by
  classical
  dsimp only
  have hU : guardedSeedSurvival T ∅ good steps i g = prefixValue T good (fun _=>1) steps i g := by
    induction steps generalizing i g with
    | zero => simp [guardedSeedSurvival,prefixValue,guardedQueryMass]
    | succ steps ih => simp [guardedSeedSurvival,prefixValue,guardedQueryMass,ih]
  rw [hU,prefixValue_eq_mixed_expectation,prefixValue_eq_mixed_expectation]
  change _≤mean (mixedLaw T steps g) (fun x=>bit (t4SeedHit F (suffixTerminal T (host g x.1) x.2))) ∧ _
  have hQ : prob (mixedLaw T steps g) (fun x=>t4SeedHit F (suffixTerminal T (host g x.1) x.2)) =
      mean (prefixLaw T steps g) (fun w=>t4SuffixProbability T F (host g w)) := by
    change mean (compoundLaw (prefixLaw T steps g) (fun w=>suffixLaw T (host g w)))
      (fun x=>bit (t4SeedHit F (suffixTerminal T (host g x.1) x.2))) = _
    exact compound_mean (prefixLaw T steps g) (fun w=>suffixLaw T (host g w))
      (fun w r=>bit (t4SeedHit F (suffixTerminal T (host g w) r)))
  change _≤prob _ _ ∧ _
  rw [hQ]
  constructor
  · apply Finset.sum_le_sum
    intro w hw
    apply mul_le_mul_of_nonneg_left _ ((prefixLaw T steps g).weight_nonneg w hw)
    by_cases h : traceGood good i g w
    · simp [h]
    · simpa [h] using (t4SuffixProbability_bounds T F (host g w)).1
  · let W := prefixLaw T steps g
    have hFail : 1 - mean W (fun w=>if traceGood good i g w then 1 else 0) =
        ∑ w∈W.outcomes, W.weight w*(if traceGood good i g w then 0 else 1) := by
      unfold mean
      calc
        _ = (∑ w∈W.outcomes,W.weight w) -
            ∑ w∈W.outcomes,W.weight w*(if traceGood good i g w then 1 else 0) := by rw [W.total]
        _ = _ := by
          rw [←Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro w _
          by_cases h : traceGood good i g w <;> simp [h]
    change _ ≤ _ + (1-mean W _)
    rw [hFail]
    unfold mean
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w hw
    by_cases hw' : traceGood good i g w
    · simp [hw']
    · simpa [hw'] using mul_le_mul_of_nonneg_left (t4SuffixProbability_bounds T F (host g w)).2
        ((prefixLaw T steps g).weight_nonneg w hw)

end
end JSP960.BookPrivateCavity.SameM

