module

public import CriticalQueryOrderedTripleWitness
public import CriticalQueryFixedSampleMoments
@[expose] public section

/-!
# True offspring and mark intensities after fixing a finite fine history
These are the actual conditional means of the fixed-size graph sample.
Only a host-dependent signed rate estimate is needed to pass to the
near-critical reference formulas.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J]
noncomputable section

/-- The true new-child mean is the initial host degree minus the processed
pair-codegrees and force-root cost, plus an error between zero and half the
ordered triple-codegree sum. Neither of the first two large terms is taken
in absolute value, so cancellation remains available to a probabilistic proof. -/
theorem actual_offspring_mean_bracket (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (x : V) (k : ℕ)
    (hk : k ≤ (actualUnseen G P D R).card) :
    let U := actualUnseen G P D R
    let C := hostHits G x P
    let A := neighborUnion G P D
    let q := (k : ℝ)/U.card
    let μ := sliceMean U k (fun S => ((children G x U S).card : ℝ))
    let lead := q * ((C.card : ℝ) - (∑ y ∈ D, (hostHits G y C).card : ℕ) -
      ((C ∩ R) \ A).card)
    let budget := (∑ e ∈ D.offDiag, (hostHits G e.1 C ∩ hostHits G e.2 C).card : ℕ)
    lead ≤ μ ∧ μ ≤ lead + q*budget/2 := by
  dsimp only
  let U := actualUnseen G P D R
  let C := hostHits G x P
  let A := neighborUnion G P D
  let q := (k : ℝ)/U.card
  change q * ((C.card : ℝ) - (∑ y ∈ D, (hostHits G y C).card : ℕ) -
      ((C ∩ R) \ A).card) ≤ sliceMean U k (fun S => ((children G x U S).card : ℝ)) ∧ _
  have hm := sliceMean_inter U (hostHits G x U) k (filter_subset _ _) hk
  change sliceMean U k (fun S => ((children G x U S).card : ℝ)) =
    (hostHits G x U).card * q at hm
  simp only [hm]
  let δ : ℕ := (∑ y ∈ D, (hostHits G y C).card) - (C∩A).card
  have hf := exact_fresh_depletion G P D R x
  change (hostHits G x U).card + (∑ y ∈ D, (hostHits G y C).card) +
      ((C ∩ R) \ A).card = C.card + δ at hf
  have hfe : ((hostHits G x U).card : ℝ) =
      (C.card : ℝ) - (∑ y ∈ D, (hostHits G y C).card : ℕ) -
      ((C ∩ R) \ A).card + δ := by
    have hcst : ((hostHits G x U).card : ℝ) + (∑ y ∈ D, (hostHits G y C).card : ℕ) +
      ((C ∩ R) \ A).card = C.card + δ := by exact_mod_cast hf
    linarith
  have hδ := actual_pair_overcount_le_ordered_triples G P D C (filter_subset _ _)
  rw [twoStep_incidence G C D] at hδ
  change 2*δ ≤ ∑ e ∈ D.offDiag, (hostHits G e.1 C ∩ hostHits G e.2 C).card at hδ
  have hcc : 2*(δ : ℝ) ≤ (∑ e ∈ D.offDiag, (hostHits G e.1 C ∩ hostHits G e.2 C).card : ℕ) := by
    exact_mod_cast hδ
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmul := mul_le_mul_of_nonneg_left hcc hq
  have hpos : 0 ≤ q*δ := by positivity
  rw [hfe]
  constructor <;> nlinarith

/-- Transfer of absolute intensity discrepancies from raw codegree sums to
the actual jointly clipped mark counts. The clipped mean is a true fine
history finite-slice expectation, not an assumed Poisson mark. -/
theorem actual_clipped_rate_compare (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U C old : Finset V) (bin : V → J) (k : ℕ)
    (hk : k ≤ U.card) (hC : hostHits G x U ⊆ C) (target : J → ℝ) :
    let q := (k : ℝ)/U.card
    (∑ j, |sliceMean U k (fun S => ((S ∩ singleMarked G x U old bin j).card : ℝ)) -
      target j|) ≤
      (∑ j, |q * rawBin G C old bin j-target j|) +
      2*q*(((∑ z ∈ C, (hostHits G z old).card) -
        ((hostHits G x U).filter (fun z => 1 ≤ (hostHits G z old).card)).card : ℕ) : ℝ) := by
  dsimp only
  let q := (k : ℝ)/U.card
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hM (j : J) : sliceMean U k
      (fun S => ((S ∩ singleMarked G x U old bin j).card : ℝ)) =
        (singleMarked G x U old bin j).card*q :=
    sliceMean_inter U _ k ((filter_subset _ _).trans (filter_subset _ _)) hk
  let Cj := fun j => (singleMarked G x U old bin j).card
  let Aj := fun j => rawBin G C old bin j
  have hB (j : J) : Cj j ≤ Aj j := singleMarked_card_le_rawBin G x U C old bin j hC
  have hstep (j : J) : |(Cj j : ℝ)*q - target j| ≤
      |q * Aj j - target j| + q*((Aj j - Cj j : ℕ) : ℝ) := by
    have hD : 0 ≤ (q * (Aj j : ℝ)) - (Cj j : ℝ)*q := by
      have hC' : (Cj j : ℝ) ≤ Aj j := by exact_mod_cast hB j
      nlinarith [mul_le_mul_of_nonneg_left hC' hq]
    have he : (Cj j : ℝ)*q-target j =
      (q*Aj j-target j) - (q*Aj j-(Cj j : ℝ)*q) := by ring
    rw [he,Nat.cast_sub (hB j)]
    have h := abs_add_le (q*Aj j-target j) (-(q*Aj j-(Cj j : ℝ)*q))
    rw [abs_neg,abs_of_nonneg hD] at h
    exact (show _ ≤ _ by simpa only [sub_eq_add_neg] using h).trans_eq (by ring)
  simp only [hM]
  have hsum := sum_le_sum (s := (univ : Finset J)) (fun j _ => hstep j)
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum] at hsum
  have hc := clip_budget_all_bins G x C U old bin hC
  have hc' : (((∑ j : J, (Aj j - Cj j)) : ℕ) : ℝ) ≤
      2*(((∑ z ∈ C, (hostHits G z old).card) -
        ((hostHits G x U).filter (fun z => 1 ≤ (hostHits G z old).card)).card : ℕ) : ℝ) := by
    exact_mod_cast hc
  change (∑ j, |(Cj j : ℝ)*q-target j|) ≤
      (∑ j, |q*Aj j-target j|) +
      2*q*(((∑ z ∈ C, (hostHits G z old).card) -
        ((hostHits G x U).filter (fun z => 1 ≤ (hostHits G z old).card)).card : ℕ) : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left hc' hq]

#print axioms actual_offspring_mean_bracket
#print axioms actual_clipped_rate_compare
end
end JSP960.CriticalQuery.FixedSample

