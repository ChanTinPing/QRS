module

public import BookJointSurvivalBaselineInput
public import BookSingleSurvivalSpreadFromGuard
@[expose] public section

/-! Convert the stopped tracking spread to the exact accepted-prefix
probability used by the annealed upper. A padded dead trace neither
contributes to this guard nor becomes a fake successful handoff. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation AnnealFixed
open JSP960.BookSingleSurvival.SpreadFromGuard
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem guardedSeedSurvival_eq_prefixValue (T : Finset Offer) (good : ℕ → Graph → Prop)
    (F : Finset Edge) (s i : ℕ) (g : Graph) :
    guardedSeedSurvival T F good s i g =
      prefixValue T good (fun H => bit (decide (F ⊆ H.toFinset))) s i g := by
  induction s generalizing i g with
  | zero =>
    by_cases hg : good i g
    · by_cases hF : F ⊆ g.toFinset
      · have h : good i g ∧ ∀ e ∈ F, e ∈ g := ⟨hg,fun e he => List.mem_toFinset.mp (hF he)⟩
        rw [guardedSeedSurvival,ite_eq_left h]
        simp [prefixValue,guardedQueryMass,hg,hF,bit]
      · have h' : ¬∀ e ∈ F, e ∈ g := fun h => hF (fun e he => List.mem_toFinset.mpr (h e he))
        rw [guardedSeedSurvival,ite_eq_right (fun h => h' h.2)]
        simp [prefixValue,guardedQueryMass,hg,hF,bit]
    · simp [guardedSeedSurvival,prefixValue,guardedQueryMass,hg]
  | succ s ih =>
    by_cases hg : good i g
    · by_cases hF : ∀ e ∈ F, e ∈ g
      · rw [guardedSeedSurvival,ite_eq_left (And.intro hg hF)]
        simp only [guardedQueryMass,prefixValue,hg,
          Finset.notMem_empty,false_implies,implies_true,and_true,ite_true]
        apply congrArg (fun x : ℝ => x/((liveProposals T g).card:ℝ))
        exact Finset.sum_congr rfl (fun t _ => ih (i+1) (removeOffer g t))
      · rw [guardedSeedSurvival,ite_eq_right (fun h => hF h.2)]
        have hV : ∀ u, prefixValue T good (fun H => bit (decide (F ⊆ H.toFinset)))
            s (i+1) (removeOffer g u) = 0 := by
          intro u
          rw [← ih]
          apply guardedSeedSurvival_failed
          exact fun h => hF (fun e he => mem_of_mem_remove (h.2 e he))
        simp only [prefixValue,guardedQueryMass,hg,Finset.notMem_empty,false_implies,implies_true]
        change 0 = (∑ u ∈ liveProposals T g,prefixValue T good _ s (i+1) (removeOffer g u)) /
          ((liveProposals T g).card:ℝ)
        simp [hV]
    · simp [guardedSeedSurvival,prefixValue,guardedQueryMass,hg]

theorem prefix_bareSeed_eq_stopped_spread (T : Finset Offer) (good : ℕ → Graph → Prop)
    (F : Finset Edge) (s i : ℕ) (g : Graph) :
    prob (prefixLaw T s g) (bareSeed (host g) (fun w => decide (traceGood good i g w)) F) =
      guardedSeedSurvival T F good s i g := by
  rw [guardedSeedSurvival_eq_prefixValue,prefixValue_eq_mixed_expectation]
  unfold prob mean
  refine Finset.sum_congr rfl (fun w _ => congrArg ((prefixLaw T s g).weight w * ·) ?_)
  by_cases hh : traceGood good i g w
  · by_cases hF : F ⊆ (host g w).toFinset <;> simp [bareSeed,hh,hF,bit]
  · simp [bareSeed,hh,bit]

theorem prefix_tracking_to_code_spread (T : Finset Offer) (good : ℕ → Graph → Prop) (g : Graph)
    (cap steps : ℕ) (m₀ Ymin δ : ℝ)
    (hm : 0 < m₀-3*(steps:ℝ)) (hYmin : 0 < Ymin) (hδ : 0 ≤ δ)
    (hε : spreadLoss cap Ymin δ ≤ 1)
    (hGood : ∀ i G, good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y : ℝ, Ymin ≤ Y ∧
        ∀ e ∈ G,
          (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) :
    let p := (m₀-3*(steps:ℝ))/m₀
    ∀ F : Finset Edge, F.card ≤ cap →
      prob (prefixLaw T steps g) (bareSeed (host g) (fun w => decide (traceGood good 0 g w)) F) ≤
        uniformSpreadMultiplier cap steps Ymin δ m₀ * p^F.card := by
  intro p F hF
  rw [prefix_bareSeed_eq_stopped_spread]
  exact uniform_spread_from_tracking T good g cap steps m₀ Ymin δ hm hYmin hδ hε hGood F hF

end JSP960.BookJointSurvival.Timeline

