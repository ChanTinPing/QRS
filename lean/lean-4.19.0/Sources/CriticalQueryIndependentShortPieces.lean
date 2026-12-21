module

public import CriticalQueryShortPieceReferenceLaw
public import CriticalQueryActualStencilPositiveProjection
@[expose] public section

/-! Different reduced short pieces are independent in the positive
reference, not in the physical replay. Product factorization survives
forgetting Steiner vertices inside each piece. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {I : Type*} [Fintype I]
variable {A B : I→Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]

def independentPieceLaws [Fintype (∀ i,A i)] (P : ∀ i,FiniteLaw (A i)) : FiniteLaw (∀ i,A i) where
  mass := fun v=>∏ i,(P i).mass (v i)
  nonneg := fun v=>prod_nonneg (fun i _=>(P i).nonneg (v i))
  total := by
    classical
    have hU : Fintype.piFinset (fun i=>(univ : Finset (A i)))=(univ : Finset (∀ i,A i)) := by
      ext v
      simp [Fintype.mem_piFinset]
    have h := prod_univ_sum (fun i=>(univ : Finset (A i))) (fun i x=>(P i).mass x)
    rw [hU] at h
    simpa only [FiniteLaw.total,prod_const_one] using h.symm

omit [∀ i,Fintype (B i)] in
theorem finite_product_of_coordinate_indicators
    [∀ i,DecidableEq (B i)]
    (P : ∀ i,FiniteLaw (A i)) (f : ∀ i,A i→B i) (v : ∀ i,A i) (w : ∀ i,B i) :
    (∏ i, if f i (v i)=w i then (P i).mass (v i) else 0)=
      if (fun i=>f i (v i))=w then ∏ i,(P i).mass (v i) else 0 := by
  classical
  by_cases he : (fun i=>f i (v i))=w
  · exact (prod_congr rfl (fun i _=>if_pos (congrFun he i))).trans (if_pos he).symm
  · have hv : ∃ i,f i (v i)≠w i := by contrapose! he; exact funext he
    obtain ⟨i,hi⟩:=hv
    rw [if_neg he,←mul_prod_erase _ _ (mem_univ i),if_neg hi,zero_mul]

theorem independent_piece_projection
    [∀ i,DecidableEq (B i)] [DecidableEq (∀ i,B i)]
    [Fintype (∀ i,A i)] [Fintype (∀ i,B i)]
    (P : ∀ i,FiniteLaw (A i)) (f : ∀ i,A i→B i) :
    mapLaw (independentPieceLaws P) (fun v i=>f i (v i)) =
      independentPieceLaws (fun i=>mapLaw (P i) (f i)) := by
  classical
  apply eqLaw_of_mass
  funext w
  change (∑ v : (∀ i,A i),if (fun i=>f i (v i))=w then (∏ i,(P i).mass (v i)) else 0)=
    ∏ i,(∑ x : A i,if f i x=w i then (P i).mass x else 0)
  calc
    _=(∑ v : (∀ i,A i),∏ i, if f i (v i)=w i then (P i).mass (v i) else 0) := by
      apply sum_congr rfl
      intro v _
      by_cases he : (fun i=>f i (v i))=w
      · rw [if_pos he]
        exact prod_congr rfl (fun i _=>(if_pos (congrFun he i)).symm)
      · rw [if_neg he]
        have hg : ∃ i,f i (v i)≠w i := by contrapose! he; exact funext he
        obtain ⟨i,hi⟩:=hg
        rw [←mul_prod_erase _ _ (mem_univ i),if_neg hi,zero_mul]
    _=_ := by
      rw [prod_univ_sum (t:=fun i=>(univ : Finset (A i)))]
      congr 1
      ext v
      simp [Fintype.mem_piFinset]

#print axioms independent_piece_projection
end
end JSP960.CriticalQuery.Predictable
