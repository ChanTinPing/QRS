module

public import CriticalQueryReferenceERLaw
public import CriticalQueryRawMarkPairs
public import CriticalQueryTrueRankHits
public import CriticalQueryActualLateMarkProductTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def iidExactMarkSet (q : ℝ) (hq : 0≤q) (hq1 : q≤1) : FiniteLaw (Finset A) :=
  mapLaw (bitField (E:=A) q hq hq1) (fun w=>(univ : Finset A).filter (fun i=>w i=true))

theorem iid_exact_marker_rate (q : ℝ) (hq : 0≤q) (hq1 : q≤1) (i : A) :
    trueMarkRate (iidExactMarkSet q hq hq1) i=q := by
  classical
  rw [trueMarkRate,iidExactMarkSet,probability_push_iff]
  have he : (fun w : A→Bool=>i∈(univ : Finset A).filter (fun j=>w j=true))=allPresent {i} := by
    funext w
    apply propext
    simp [allPresent]
  rw [he]
  have hh := eventProb_all_present ({i} : Finset A) q hq hq1
  unfold eventProb at hh
  unfold probability
  simpa only [card_singleton,pow_one] using hh

theorem iid_exact_marker_multi_debt (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    markMultiWeight (iidExactMarkSet (A:=A) q hq hq1)≤((Fintype.card A:ℝ)*q)^2 := by
  classical
  unfold iidExactMarkSet
  apply (mark_multi_debt_ordered_pairs _ _).trans
  have hh (e : A×A) (he : e∈(univ : Finset A).offDiag) :
      probability (bitField (E:=A) q hq hq1)
        (fun w=>e.1∈(univ : Finset A).filter (fun j=>w j=true) ∧
          e.2∈(univ : Finset A).filter (fun j=>w j=true))=q^2 := by
    have hE : e.1≠e.2 := (mem_offDiag.mp he).2.2
    have hS : (fun w : A→Bool=>e.1∈(univ : Finset A).filter (fun j=>w j=true) ∧
          e.2∈(univ : Finset A).filter (fun j=>w j=true))=allPresent {e.1,e.2} := by
      funext w
      apply propext
      simp [allPresent,forall_eq_or_imp]
    rw [hS]
    have hE' := eventProb_all_present ({e.1,e.2} : Finset A) q hq hq1
    unfold eventProb at hE'
    unfold probability
    have hmem : e.1∉({e.2}:Finset A) := by simp [hE]
    have hcard : ({e.1,e.2}:Finset A).card=2 := by rw [card_insert_of_not_mem hmem,card_singleton]
    simpa only [hcard] using hE'
  have hEq := sum_congr (rfl : (univ : Finset A).offDiag=(univ : Finset A).offDiag)
    (fun e he=>hh e he)
  rw [hEq,sum_const,nsmul_eq_mul,offDiag_card,card_univ,←Nat.mul_sub_one]
  have hN : (((Fintype.card A)*(Fintype.card A-1):ℕ):ℝ)≤(Fintype.card A:ℝ)^2 := by
    rw [←Nat.cast_pow]
    exact_mod_cast (by simpa only [pow_two] using
      Nat.mul_le_mul_left (Fintype.card A) (Nat.sub_le (Fintype.card A) 1) :
      Fintype.card A*(Fintype.card A-1)≤Fintype.card A^2)
  calc
    _≤(Fintype.card A:ℝ)^2*q^2 := mul_le_mul_of_nonneg_right hN (sq_nonneg q)
    _=_ := by ring

theorem iid_exact_marker_categorical_tv (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hm : (∑ _ : A,q)≤1) :
    halfMassL1 (iidExactMarkSet (A:=A) q hq hq1)
      (mapLaw (categoricalHazard (fun _ : A=>q) (fun _=>hq) hm) singletonMark)≤
    (3/2)*((Fintype.card A:ℝ)*q)^2 := by
  have H := maximal_mark_step_from_marginals (iidExactMarkSet (A:=A) q hq hq1) (fun _=>q) (fun _=>hq) hm
  apply H.trans
  unfold hazardL1
  simp only [iid_exact_marker_rate,sub_self,abs_zero,sum_const_zero,zero_add]
  exact mul_le_mul_of_nonneg_left (iid_exact_marker_multi_debt q hq hq1) (by norm_num)

#print axioms iid_exact_marker_categorical_tv
end
end JSP960.CriticalQuery.FixedSample
