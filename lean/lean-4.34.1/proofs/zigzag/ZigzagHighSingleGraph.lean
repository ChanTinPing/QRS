module

public import ZigzagSingleTaggedWindow
public import ZigzagSingleMarkerProduct
@[expose] public section

/-! The actual integrated high-side single term has the benchmark
used to normalize the same-residue graph pair window. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

private theorem highSingleMarkedTerm_mean {x b k : ℕ} (P : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool) :
    finiteMean (fun G => (highMarkedTerm (b:=b) k P T a true).weight (fun U => inside U.val) G) =
      exp (fairIntensity (highLabelProb b (topTilt x k b) a true))*
        taggedGraphMass (internal P) (highSideField T (highLabelProb b (topTilt x k b) a true))
          univ (highLabelPenalty b (topTilt x k b) a true) := by
  unfold highMarkedTerm MarkedTerm.weight taggedGraphMass finiteMean
  dsimp only
  rw [← mul_sum,sub_eq_add_neg,exp_add,neg_div]
  ring

private theorem highSingleMarkedExponent {x b k : ℕ} (P : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (pc : ∀ D ∈ P, D.card ≤ b) (hb : 2 ≤ b)
    (small : topTilt x k b*(1+4*(b:ℝ)^2) ≤ 1/2) :
    let β := topTilt x k b
    let z := highLabelProb b β a true
    taggedEffectiveExponent (internal P) (highSideField T z) (highLabelPenalty b β a true)+fairIntensity z =
      -( (internal P).card:ℝ)*log 2-T*(internal P).card/2+((ER.pairs x).card:ℝ)*T^2/8+
        ∑ D ∈ topBlocks P b, log (1-highTagProb b β a true D) := by
  intro β z
  have bn : 0 ≤ β := by unfold β topTilt topPoissonMean; positivity
  have h (U : Label x b) : 0 < 1-z U := by
    have h := (highTagProb_bounds bn (by omega) (mem_powersetCard.mp U.property).2 a true).2.trans small
    change z U ≤ 1/2 at h
    linarith
  have tag (U : Label x b) : 1-exp (-(highLabelPenalty b β a true U)) = z U := by
    unfold highLabelPenalty
    rw [neg_neg,exp_log (h U)]
    exact sub_sub_cancel _ _
  have a₁ (e : Fin x × Fin x) : highSideField T z e/2+fairEdgeIntensity z e = T/2 := by unfold highSideField; ring
  have a₂ (e : Fin x × Fin x) : highSideField T z e+2*fairEdgeIntensity z e = T := by unfold highSideField; ring
  have forced : (forcedTags (internal P) (univ : Finset (Label x b)) (fun U => inside U.val)).image Subtype.val =
      topBlocks P b := by
    have e := forcedTags_pair pd (show (↑(∅ : Finset (Block x)) : Set (Block x)).PairwiseDisjoint id by simp)
      pc (by simp) hb
    simpa only [internal,biUnion_empty,union_empty,topBlocks] using e
  unfold taggedEffectiveExponent
  simp_rw [tag,a₁,a₂,sum_const,nsmul_eq_mul]
  have costs : -(∑ U ∈ forcedTags (internal P) (univ : Finset (Label x b)) (fun U => inside U.val),
      highLabelPenalty b β a true U) = ∑ D ∈ topBlocks P b, log (1-highTagProb b β a true D) := by
    rw [← forced,sum_image]
    · simp only [highLabelPenalty,highLabelProb,sum_neg_distrib,neg_neg]
    · exact fun _ _ _ _ h => Subtype.ext h
  rw [sub_eq_add_neg (-( (internal P).card:ℝ)*log 2),costs]
  ring

theorem highSingleGraphMass_mark_bound {x b k : ℕ} (P : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (pc : ∀ D ∈ P, D.card ≤ b) (hb : 2 ≤ b)
    (small : topTilt x k b*(1+4*(b:ℝ)^2) ≤ 1/2) (ε : ℝ)
    (err : let z := highLabelProb b (topTilt x k b) a true
      let γ := highLabelPenalty b (topTilt x k b) a true
      |log (taggedGraphMass (internal P) (highSideField T z) univ γ)-
        taggedEffectiveExponent (internal P) (highSideField T z) γ| ≤ ε) :
    let M := finiteMean (fun G => (highMarkedTerm (b:=b) k P T a true).weight (fun U => inside U.val) G)
    let E := -((internal P).card:ℝ)*log 2-T*(internal P).card/2+((ER.pairs x).card:ℝ)*T^2/8
    let F := ∏ D ∈ topBlocks P b, (1-highTagProb b (topTilt x k b) a true D)
    exp (E-ε)*F ≤ M ∧ M ≤ exp (E+ε)*F := by
  intro M E F
  let β := topTilt x k b
  let z := highLabelProb b β a true
  let γ := highLabelPenalty b β a true
  let R := internal P
  let θ := highSideField T z
  let G := taggedGraphMass R θ univ γ
  let L := taggedEffectiveExponent R θ γ
  have gp : 0 < G := by
    let empty : Graph x := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    unfold G taggedGraphMass
    have term : 0 < fieldTerm R θ empty*tagPenalty (univ : Finset (Label x b)) (fun U => inside U.val) γ empty := by
      unfold empty fieldTerm Zigzag.miss tagPenalty
      simp only [disjoint_empty_left,ite_true,one_mul]
      positivity
    have s := term.trans_le (single_le_sum (f:=fun H : Graph x => fieldTerm R θ H*
      tagPenalty (univ : Finset (Label x b)) (fun U => inside U.val) γ H)
      (fun H _ => by unfold fieldTerm Zigzag.miss tagPenalty; positivity) (mem_univ empty))
    positivity
  have a₁ : exp (L-ε) ≤ G := by
    rw [← exp_log gp]
    exact exp_le_exp.mpr (by have h := (abs_le.mp err).1; change -ε ≤ log G-L at h; linarith)
  have a₂ : G ≤ exp (L+ε) := by
    rw [← exp_log gp]
    exact exp_le_exp.mpr (by have h := (abs_le.mp err).2; change log G-L ≤ ε at h; linarith)
  have identity := highSingleMarkedExponent P T a pd pc hb small (k:=k)
  change L+fairIntensity z = E+_ at identity
  have Fexp : F = exp (∑ D ∈ topBlocks P b, log (1-highTagProb b β a true D)) := by
    unfold F
    rw [exp_sum]
    refine prod_congr rfl fun D hd => ?_
    symm
    apply exp_log
    have bn : 0 ≤ β := by unfold β topTilt topPoissonMean; positivity
    have hs : D.card = b := (mem_filter.mp hd).2
    have h := (highTagProb_bounds bn (by omega) hs a true).2.trans small
    linarith
  let S := ∑ D ∈ topBlocks P b, log (1-highTagProb b β a true D)
  change L+fairIntensity z = E+S at identity
  change F = exp S at Fexp
  rw [Fexp,show M = exp (fairIntensity z)*G from highSingleMarkedTerm_mean P T a]
  constructor
  · calc
      _ = exp (fairIntensity z)*exp (L-ε) := by rw [← exp_add,← exp_add]; congr 1; linarith only [identity]
      _ ≤ _ := mul_le_mul_of_nonneg_left a₁ (exp_pos _).le
  · calc
      _ ≤ exp (fairIntensity z)*exp (L+ε) := mul_le_mul_of_nonneg_left a₂ (exp_pos _).le
      _ = _ := by rw [← exp_add,← exp_add]; congr 1; linarith only [identity]

end Response.Zigzag.Replica.FibreRepair
