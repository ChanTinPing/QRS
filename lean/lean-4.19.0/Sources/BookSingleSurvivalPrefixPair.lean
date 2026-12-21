module

public import BookSingleSurvivalPrefixExpectation
@[expose] public section

/-! # Annealed per-pair risk for actual positive book queries -/
namespace JSP960.BookSingleSurvival.PrefixPair
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open PrefixExpectation AnnealFixed SeedAndAncestors MarkedCover MarkedReplay OffPathEnvelope WitnessMass
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- The full genuine score of a fixed marked pair keeps one extra
prefix edge in its short and initially-extra branches. The long
branch is kept explicit until choosing the depth. -/
theorem marked_pair_prefix_risk
    {J : Type*} [DecidableEq J]
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (r s : Tags J) (d n B K : ℕ)
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (D p S : ℝ) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S)
    (hDcal : D = (n:ℝ)*p^2) (hB : (B:ℝ) ≤ (K:ℝ)*D)
    (hSpread : ∀ F : Finset Edge,
      F.card ≤ (markedSeed u v tip ({r.2,s.2} : Finset J)).card+6*d+1 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card) :
    let marks : Finset J := {r.2,s.2}
    let seed := markedSeed u v tip marks
    prefixValue T good (fun H => if seed ⊆ H.toFinset
      then PairScore.markedRisk u v huv tip hInj away r s H d n B D else 0)
      steps i g ≤
      ((64:ℝ)/((3:ℝ)/4)^2 * (scale D)^27 + 16)*S*p^(2*marks.card+1) +
      (2 * ((scale D)^3/((3:ℝ)/4)^2) * (scale D)^(4*K) / (2:ℝ)^d)*S*p^(2*marks.card) := by
  classical
  intro marks seed
  let U := markedVerts u v tip marks
  let phy : Fin 4 → Finset Edge := fun z => {watchedEdge u v tip (indexedRoots r s z)}
  let labs := markedLabels u v huv tip hInj away marks
  let Lc := 2 * (((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d)
  let extr (H : Graph) : ℝ := if seed ⊆ H.toFinset ∧ PairScore.seedExtra H seed U then 1 else 0
  let short (H : Graph) : ℝ :=
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ code : CodeEvent.Code n (marks.card+2) a.1 b.1 c.1,
      if PairScore.isLive code phy seed labs H then PairScore.clockCoef D a.1 b.1 c.1 else 0
  change ∀ F : Finset Edge, F.card ≤ seed.card+6*d+1 → _ at hSpread
  have hV : marks.card+2 ≤ 4 := by
    have h := Finset.card_insert_le r.2 ({s.2} : Finset J)
    simp only [Finset.card_singleton] at h
    exact (show marks.card+2 ≤ 4 by change ({r.2,s.2} : Finset J).card+2 ≤ 4; omega)
  have hSeed := markedSeed_card u v huv tip hInj away marks
  have hU := marked_verts_card u v huv tip hInj away marks
  have heq :
      (fun H => if seed ⊆ H.toFinset
      then PairScore.markedRisk u v huv tip hInj away r s H d n B D else 0) =
      fun H => pay seed Lc H + extr H + short H := by
    funext H
    by_cases h : seed ⊆ H.toFinset
    · have hh : ∀ e ∈ seed, e ∈ H := fun e he => List.mem_toFinset.mp (h he)
      rw [ite_eq_left h,pay,ite_eq_left hh]
      simp only [extr,true_and,h]
      rfl
    · have hh : ¬∀ e ∈ seed, e ∈ H := fun hf => h (fun e he => List.mem_toFinset.mpr (hf e he))
      have hShort : short H = 0 := by
        unfold short
        have hnot (a b c : Fin d) (code : CodeEvent.Code n (marks.card+2) a.1 b.1 c.1) :
            ¬PairScore.isLive code phy seed labs H :=
          fun hLive => h ((FixedGate.guard_spec code phy seed labs hLive.1).1.trans hLive.2)
        simp only [ite_eq_right (hnot _ _ _ _),Finset.sum_const_zero]
      rw [ite_eq_right h,pay,ite_eq_right hh,hShort]
      simp only [extr,h,false_and,ite_false,add_zero]
  have hShort := prefix_all_short_codes (marks.card+2) n d marks.card hV phy seed labs
    hSeed T good steps i g D p S hD hp hS hDcal hSpread
  have hExtra := prefix_seed_extra_score seed U T good steps i g p S hp hS
    (fun F hF => hSpread F (by rw [hF]; omega))
  change prefixValue T good extr steps i g ≤ _ at hExtra
  rw [hSeed] at hExtra
  have hU' : (U.card:ℝ)^2 ≤ 16 := by
    have hh : U.card ≤ 4 := hU.trans_le hV
    have hhh : (U.card:ℝ) ≤ 4 := by exact_mod_cast hh
    nlinarith only [hhh,Nat.cast_nonneg (α:=ℝ) U.card]
  have hE := hExtra.trans (mul_le_mul_of_nonneg_right hU' (by positivity : 0 ≤ S*p^(2*marks.card+1)))
  have hLc : 0 ≤ Lc := by
    have htt := AnnealedBudget.timeBudget_nonneg hD
    have hss := scale_pos hD.le
    unfold Lc coeff
    positivity
  have hMass := hSpread seed (by omega)
  have hLong := MarkedAverage.long_depth_tail B D hD K d hB
  have hL : prefixValue T good (pay seed Lc) steps i g ≤
      (2 * ((scale D)^3/((3:ℝ)/4)^2) * (scale D)^(4*K) / (2:ℝ)^d)*S*p^(2*marks.card) := by
    rw [prefix_pay]
    refine (mul_le_mul_of_nonneg_left hMass hLc).trans ?_
    rw [hSeed]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLong (by norm_num : 0 ≤ (2:ℝ)))
      (show 0 ≤ S*p^(2*marks.card) by positivity)
    exact hh.trans_eq (by ring)
  change prefixValue T good short steps i g ≤ _ at hShort
  rw [heq,prefix_add,prefix_add]
  refine (add_le_add (add_le_add hL hE) hShort).trans_eq ?_
  ring

end
end JSP960.BookSingleSurvival.PrefixPair

