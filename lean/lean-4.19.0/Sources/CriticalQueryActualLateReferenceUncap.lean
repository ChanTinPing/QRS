module

public import CriticalQueryActualLateCanonicalFullTV
public import CriticalQueryActualLateCountWidthTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem fixed_law_conditioning_half_l1 {A : Type*} [Fintype A] (P : FiniteLaw A)
    (s : A→Prop) [DecidablePred s] (hP : 0<probability P s) :
    halfMassL1 P (conditionalEventLaw P s hP)=probability P (fun x=>¬s x) := by
  classical
  let z := probability P s
  have hz : 0<z := hP
  have hc := probability_compl_sum P s
  have hnp : 0≤probability P (fun x=>¬s x) := by
    unfold probability
    apply sum_nonneg
    intro x _
    split
    · exact P.nonneg _
    · exact le_rfl
  have hz1 : z≤1 := by dsimp [z]; linarith
  have ht (x : A) : |P.mass x-(conditionalEventLaw P s hP).mass x|=
      (if s x then P.mass x*(1/z-1) else P.mass x) := by
    by_cases h : s x
    · have hA : P.mass x≤P.mass x/z :=
        (le_div_iff₀ hz).mpr (by nlinarith [mul_le_mul_of_nonneg_left hz1 (P.nonneg x)])
      simp only [conditionalEventLaw,h,if_true]
      change |P.mass x-P.mass x/z|=P.mass x*(1/z-1)
      rw [abs_of_nonpos (sub_nonpos.mpr hA)]
      ring
    · simp [conditionalEventLaw,h,abs_of_nonneg (P.nonneg x)]
  unfold halfMassL1
  simp_rw [ht]
  have hX : (∑ x, (if s x then P.mass x*(1/z-1) else P.mass x))=
      (∑ x,(if s x then P.mass x else 0)*(1/z-1)) + probability P (fun x=>¬s x) := by
    unfold probability
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases h : s a <;> simp [h]
  rw [hX,←sum_mul]
  have hZ : (∑ i, if s i then P.mass i else 0)=z := by
    unfold z probability
    apply sum_congr rfl
    intro i _
    by_cases hi : s i <;> simp only [if_pos,if_neg,hi]
  rw [hZ]
  have hh : z*(1/z-1)=1-z := by field_simp
  rw [hh]
  change z+probability P (fun x=>¬s x)=1 at hc
  linarith

theorem bound_row_cap_half_l1 {W : ℕ} (r C : ℕ)
    (p t : ℝ) (hp : 0<p) (hp1 : p<1) (ht : 0≤t)
    (h : List (IntegerAction W)) :
    halfMassL1 (referenceIntegerKernel p hp.le hp1.le (literalReferenceRemaining r) h)
      (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h)≤
      Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C) := by
  cases hN : literalReferenceRemaining r h with
  | none => simpa [referenceIntegerKernel,cappedIntegerReference,hN,halfMassL1] using
      (Real.exp_nonneg ((r:ℝ)*p*(Real.exp t-1)-t*C))
  | some R =>
    let P := iid p hp.le hp1.le R
    let s := fun w=>rawIidCount R w≤C
    let g := fun w=>some (clippedPhysicalBitCount W R w)
    have hP := bounded_iid_event_positive p hp hp1 R C
    rw [referenceIntegerKernel,cappedIntegerReference,hN]
    change halfMassL1 (mapLaw (mapLaw P (clippedPhysicalBitCount W R)) some)
      (mapLaw (conditionalEventLaw P s hP) g)≤_
    rw [map_comp_law]
    have hh : 0≤p*(Real.exp t-1) := mul_nonneg hp.le (sub_nonneg.mpr (Real.one_le_exp ht))
    have hr : (R:ℝ)≤r := by
      unfold literalReferenceRemaining at hN
      split at hN
      · simp at hN
      · exact_mod_cast ((Option.some.inj hN).symm.trans_le (Nat.sub_le ..))
    apply (halfMassL1_mapLaw_contraction P (conditionalEventLaw P s hP) g).trans
    rw [fixed_law_conditioning_half_l1]
    change probability P (fun x=>¬rawIidCount R x≤C)≤_
    simp only [not_le]
    apply (raw_iid_count_tail p hp.le hp1.le R C t ht).trans
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hr hh]

theorem finite_path_uniform_tv_bound {A : Type*} [Fintype A] (P Q : List A→FiniteLaw A)
    (ε : ℝ) (hp : ∀ h,halfMassL1 (P h) (Q h)≤ε) (n : ℕ) (h : List A) :
    halfMassL1 (pathLaw P h n) (pathLaw Q h n)≤(n:ℝ)*ε := by
  induction n generalizing h with
  | zero => simp [pathLaw,halfMassL1]
  | succ n ih =>
    change halfMassL1 (join (P h) (fun a=>pathLaw P (a::h) n))
      (join (Q h) (fun a=>pathLaw Q (a::h) n))≤_
    apply (halfMassL1_join _ _ _ _).trans
    have hM : pathMean (P h) (fun a=>halfMassL1 (pathLaw P (a::h) n) (pathLaw Q (a::h) n))≤(n:ℝ)*ε := by
      apply (finite_path_mean_le_positive (P h) _ (fun _=>(n:ℝ)*ε) (fun a _=>ih (a::h))).trans
      rw [finite_path_mean_const]
    have hT := add_le_add (hp h) hM
    push_cast
    linarith

/-- Recapping the reference only costs the raw birth-count tail. This
also works with the complete independent marker tape appended through
any common postprocessing kernel depending on the integer calendar. -/
theorem reference_uncapped_to_capped_counts_tv {W : ℕ} (r cap K : ℕ)
    (p t : ℝ) (hp : 0<p) (hp1 : p<1) (ht : 0≤t) :
    halfMassL1 (pathLaw (referenceIntegerKernel (W:=W) p hp.le hp1.le (literalReferenceRemaining r)) [] K)
      (pathLaw (cappedIntegerReference p hp hp1 cap (literalReferenceRemaining r)) [] K)≤
      (K:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*cap) :=
  finite_path_uniform_tv_bound _ _ _ (bound_row_cap_half_l1 r cap p t hp hp1 ht) K []

#print axioms reference_uncapped_to_capped_counts_tv
end
end JSP960.CriticalQuery.FixedSample

