module

public import TrueFourCycleSameMOrdinaryThickRawRank
@[expose] public section

/-! Source only. Both orientations of the native raw quarter score on the original accepted rank. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

private theorem ordinary_raw_stopped_scalar_smul (T : Finset Offer) (active : ℕ→Graph→Prop)
    (f : ℕ→Graph→Offer→ℝ) (s : ℝ) {k : ℕ} (i : ℕ) (G : Graph) (z : ℝ)
    (w : PrefixTrace k) :
    ordinaryStoppedScalar T active (fun j S t=>s*f j S t) i G (s*z) w =
      s*ordinaryStoppedScalar T active f i G z w := by
  induction k generalizing i G z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,w⟩ := w
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · cases t with
      | none => simp only [ordinaryStoppedScalar,ite_eq_left h]
      | some t =>
        simp only [ordinaryStoppedScalar,ite_eq_left h,←mul_add]
        exact ih (i+1) (removeOffer G t) (z+f i G t) w
    · simp only [ordinaryStoppedScalar,ite_eq_right h]

theorem ordinary_true_rank_quarter_raw_oriented_tail (n : ℕ) (hn : 12≤n)
    (active : ℕ→Graph→Prop) (P s : ℝ) (hP : 1≤P) (hs : |s|=1) {u : ℝ} (hu : 0<u) :
    let T := physicalCompleteOffers n
    let G := physicalCompleteGraph n
    let A := actualCut (1/4:ℝ) n
    let p := sharedBFLp n
    (∀ i<A,∀ H,active i H →
      |ordinaryLiveMean T (fun j S t=>ordinaryThickRawScore n (j+1) (removeOffer S t)-
        ordinaryThickRawScore n j S) i H|≤1073741824*
        (P^3*(n:ℝ)^(-(5/4:ℝ))*(p i)^(-(7/2:ℝ))+(n:ℝ)^(-(1:ℝ))*(p i)^(-(2:ℝ)))) →
    (∀ i<A,∀ H,active i H → ∀ t∈liveProposals T H,
      |ordinaryThickRawScore n (i+1) (removeOffer H t)-ordinaryThickRawScore n i H|≤262144*(p i)⁻¹) →
    prob (actualRankLaw T) (fun z=>
      let w := acceptedTrace A (scan G (rankList z)).2
      decide (traceGood (fun i S=>active i S ∧ (liveProposals T S).Nonempty) 0 G w ∧
        s*ordinaryThickRawScore n A (host G w)< -2*u)) ≤
      (262144^2:ℝ)*(n:ℝ)^(9/4:ℝ)/u^2+
      1073741824*(P^3*(n:ℝ)^(11/8:ℝ)+(n:ℝ)^(5/4:ℝ))/u := by
  intro T G A p hD hJ
  let c (i : ℕ) : ℝ := 1073741824*(P^3*(n:ℝ)^(-(5/4:ℝ))*(p i)^(-(7/2:ℝ))+
    (n:ℝ)^(-(1:ℝ))*(p i)^(-(2:ℝ)))
  let b (i : ℕ) : ℝ := (262144^2:ℝ)*(p i)^(-(2:ℝ))
  let C (i : ℕ) (_ : Graph) := if i<A then c i else 0
  let B (i : ℕ) := if i<A then b i else 0
  let raw := ordinaryThickRawJump n A
  let f (i : ℕ) (S : Graph) (t : Offer) := s*raw i S t
  have hs2 : s^2=1 := by rw [←sq_abs,hs,one_pow]
  let good := fun i S=>active i S ∧ (liveProposals T S).Nonempty
  have hIndexPos (i : ℕ) (hi : i<A) : 0<p i :=
    native_degree_grid_p_pos hn (hi.le.trans (ordinary_quarter_cut_le_shared n (by omega)))
  have hc (i : ℕ) (hi : i<A) : 0≤c i := by
    have hp := hIndexPos i hi
    have hP0 := zero_le_one.trans hP
    unfold c
    positivity
  have hb (i : ℕ) (hi : i<A) : 0≤b i := by
    have hp := hIndexPos i hi
    unfold b
    positivity
  have hC (i : ℕ) (S : Graph) : 0≤C i S := by
    unfold C
    split
    · exact hc i ‹i<A›
    · exact le_rfl
  have hB (i : ℕ) : 0≤B i := by
    unfold B
    split
    · exact hb i ‹i<A›
    · exact le_rfl
  have hShift (i : ℕ) (S : Graph) (h : active i S) (_ : (liveProposals T S).Nonempty) :
      -C i S≤ordinaryLiveMean T f i S := by
    by_cases hi : i<A
    · have hMean : ordinaryLiveMean T f i S = s*ordinaryLiveMean T raw i S := by
        unfold ordinaryLiveMean f
        rw [←mul_sum,mul_div_assoc]
      have hA : |ordinaryLiveMean T raw i S|≤c i := by
        simpa only [raw,ordinaryLiveMean,ordinaryThickRawJump,ite_eq_left hi,c] using hD i hi S h
      change -(if i<A then c i else 0)≤_
      rw [ite_eq_left hi,hMean]
      have hAbs : |s*ordinaryLiveMean T raw i S|≤c i := by rwa [abs_mul,hs,one_mul]
      exact (abs_le.mp hAbs).1
    · simp [C,f,raw,ordinaryLiveMean,ordinaryThickRawJump,hi]
  have hStep (i : ℕ) (S : Graph) (h : active i S) (t : Offer) (ht : t∈liveProposals T S) :
      (f i S t)^2≤B i := by
    by_cases hi : i<A
    · have hpi := hIndexPos i hi
      have H := pow_le_pow_left₀ (abs_nonneg _) (hJ i hi S h t ht) 2
      rw [sq_abs,mul_pow,inv_pow,←Real.rpow_two (p i),←Real.rpow_neg hpi.le] at H
      simpa only [B,f,raw,ordinaryThickRawJump,b,ite_eq_left hi,mul_pow,hs2,one_mul] using H
    · simp [B,f,raw,ordinaryThickRawJump,hi]
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  have hL := ordinary_actual_stopped_raw_rank_lower_tail T active f C A G
    (completeInitial_nodup n) hC B hB hShift hStep e hu
  have hPred :
      (fun z : ActualRank T =>
        let w := acceptedTrace A (scan G (rankList z)).2
        decide (traceGood good 0 G w ∧ s*ordinaryThickRawScore n A (host G w)< -2*u)) =
      (fun z : ActualRank T =>
        let w := acceptedTrace A (scan G (rankList z)).2
        decide (traceGood good 0 G w ∧ ordinaryStoppedScalar T active f 0 G 0 w< -2*u)) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor <;> intro H <;> refine ⟨H.1,?_⟩
    · have h := ordinary_thick_raw_trace_telescopes n A T active A 0 G
        (acceptedTrace A (scan G (rankList z)).2) 0 (by omega) H.1
      rw [Nat.zero_add,zero_add,ordinary_thick_initial_complete_zero n hn,sub_zero] at h
      have hScale := ordinary_raw_stopped_scalar_smul T active raw s 0 G 0
        (acceptedTrace A (scan G (rankList z)).2)
      rw [mul_zero,h] at hScale
      exact hScale.trans_lt H.2
    · have h := ordinary_thick_raw_trace_telescopes n A T active A 0 G
        (acceptedTrace A (scan G (rankList z)).2) 0 (by omega) H.1
      rw [Nat.zero_add,zero_add,ordinary_thick_initial_complete_zero n hn,sub_zero] at h
      have hScale := ordinary_raw_stopped_scalar_smul T active raw s 0 G 0
        (acceptedTrace A (scan G (rankList z)).2)
      rw [mul_zero,h] at hScale
      exact hScale.symm.trans_lt H.2
  obtain ⟨h2,_⟩ := ordinary_quarter_integer_grid_powers hn
  have huB : (∑ i∈range A,B i)≤(262144^2:ℝ)*(n:ℝ)^(9/4:ℝ) := by
    have HB : (∑ i∈range A,B i)=(262144^2:ℝ)*(∑ i∈range A,(p i)^(-(2:ℝ))) := by
      rw [mul_sum]
      exact sum_congr rfl (fun i hi=>by simp only [B,b,ite_eq_left (mem_range.mp hi)])
    rw [HB]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have huC : (∑ i∈range A,guardedHostMean T good (C i) i 0 G)≤
      1073741824*(P^3*(n:ℝ)^(11/8:ℝ)+(n:ℝ)^(5/4:ℝ)) := by
    calc
      _ ≤ ∑ i∈range A,c i := sum_le_sum (fun i hi=>by
        have H := degree_gate_guarded_mean_const_le T good (c i) (hc i (mem_range.mp hi)) i 0 G
        simpa only [C,ite_eq_left (mem_range.mp hi)] using H)
      _ ≤ _ := by
        unfold c
        simp only [←mul_sum,sum_add_distrib]
        obtain ⟨h7,_,_⟩ := ordinary_quarter_propagated_rate_bills hn (P^3) (pow_nonneg (zero_le_one.trans hP) _)
        obtain ⟨_,h2',_⟩ := ordinary_quarter_propagated_rate_bills hn 1 zero_le_one
        simp only [←mul_sum] at h7
        simp only [one_mul,←mul_sum] at h2'
        exact mul_le_mul_of_nonneg_left (add_le_add h7 h2') (by norm_num)
  rw [hPred]
  exact hL.trans (add_le_add (div_le_div_of_nonneg_right huB (sq_nonneg u))
    (div_le_div_of_nonneg_right huC hu.le))

#print axioms ordinary_true_rank_quarter_raw_oriented_tail
end
end JSP960.TrueFourCycle
