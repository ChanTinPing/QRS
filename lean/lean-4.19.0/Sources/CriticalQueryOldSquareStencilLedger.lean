module

public import CriticalQueryTwoIsolatedRoleProduct
public import CriticalQueryOrderedCountDisintegration
@[expose] public section

/-! The double-triple ledgers sum to an actual squared old-exposure
bound. Terms are counted once as ordered pairs of triple witnesses;
the dense 4/5-piece terms use two isolated roles, the 3-piece terms
one and the remaining terms none. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq J]

def oldSquareStencilSet (C : I→Finset J) : Finset (I×J×J) :=
  univ.filter (fun a=>a.2.1∈C a.1 ∧ a.2.2∈C a.1)

theorem old_square_stencil_reindex (C : I→Finset J) (f : I×J×J→ℝ) :
    (∑ a∈oldSquareStencilSet C,f a)=∑ i,∑ j∈C i,∑ k∈C i,f (i,j,k) := by
  classical
  rw [oldSquareStencilSet,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  have he (j k : J) : (if j∈C i ∧ k∈C i then f (i,j,k) else 0)=
      (if j∈C i then (if k∈C i then f (i,j,k) else 0) else 0) := by
    by_cases hj : j∈C i <;> by_cases hk : k∈C i <;> simp [hj,hk]
  have hI (j : J) : (∑ k,if j∈C i ∧ k∈C i then f (i,j,k) else 0)=
      if j∈C i then (∑ k∈C i,f (i,j,k)) else 0 := by
    simp_rw [he]
    by_cases hJ : j∈C i
    · simp only [hJ,if_true,←sum_filter,filter_mem_eq_inter,univ_inter]
    · simp [hJ]
  simp_rw [hI]
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter]

theorem pathMean_old_square_stencil (P : FiniteLaw Ω) (C : I→Finset J)
    (W : Ω→I→J→ℝ) (loss : Ω→I→ℝ)
    (hn : ∀ v i j,0≤W v i j) (hl : ∀ v i,0≤loss v i)
    (hMajor : ∀ v i,loss v i≤∑ j∈C i,W v i j) :
    pathMean P (fun v=>∑ i,loss v i^2)≤
      ∑ a∈oldSquareStencilSet C,pathMean P (fun v=>W v a.1 a.2.1*W v a.1 a.2.2) := by
  have hM (v : Ω) : (∑ i,loss v i^2)≤∑ a∈oldSquareStencilSet C,W v a.1 a.2.1*W v a.1 a.2.2 := by
    rw [old_square_stencil_reindex]
    apply sum_le_sum
    intro i _
    have h0 : 0≤∑ j∈C i,W v i j := sum_nonneg (fun j _=>hn v i j)
    have hSq : loss v i^2≤(∑ j∈C i,W v i j)^2 := by
      have HH := mul_nonneg (sub_nonneg.mpr (hMajor v i)) (add_nonneg h0 (hl v i))
      nlinarith
    refine hSq.trans_eq ?_
    simp only [pow_two,sum_mul,mul_sum]
    exact sum_congr rfl (fun j _=>sum_congr rfl (fun k _=>mul_comm _ _))
  unfold pathMean
  apply (sum_le_sum (fun v _=>mul_le_mul_of_nonneg_left (hM v) (P.nonneg v))).trans_eq
  simp only [mul_sum,mul_assoc]
  exact sum_comm

theorem old_square_bound_three_piece_regimes (P : FiniteLaw Ω) (C : I→Finset J)
    (W : Ω→I→J→ℝ) (loss : Ω→I→ℝ) (piece : I×J×J→ℕ)
    (hn : ∀ v i j,0≤W v i j) (hl : ∀ v i,0≤loss v i)
    (hMajor : ∀ v i,loss v i≤∑ j∈C i,W v i j)
    (Mlo Mmid Mhi : ℝ)
    (hLo : ∀ a∈oldSquareStencilSet C,piece a≤2→
      pathMean P (fun v=>W v a.1 a.2.1*W v a.1 a.2.2)≤Mlo)
    (hMid : ∀ a∈oldSquareStencilSet C,piece a=3→
      pathMean P (fun v=>W v a.1 a.2.1*W v a.1 a.2.2)≤Mmid)
    (hHi : ∀ a∈oldSquareStencilSet C,4≤piece a→
      pathMean P (fun v=>W v a.1 a.2.1*W v a.1 a.2.2)≤Mhi) :
    pathMean P (fun v=>∑ i,loss v i^2)≤
      (((oldSquareStencilSet C).filter (fun a=>piece a≤2)).card:ℝ)*Mlo+
      (((oldSquareStencilSet C).filter (fun a=>piece a=3)).card:ℝ)*Mmid+
      (((oldSquareStencilSet C).filter (fun a=>4≤piece a)).card:ℝ)*Mhi := by
  apply (pathMean_old_square_stencil P C W loss hn hl hMajor).trans
  let T := oldSquareStencilSet C
  have he (a : I×J×J) (ha : a∈T) :
      pathMean P (fun v=>W v a.1 a.2.1*W v a.1 a.2.2)≤
        (if piece a≤2 then Mlo else 0)+(if piece a=3 then Mmid else 0)+(if 4≤piece a then Mhi else 0) := by
    by_cases hL : piece a≤2
    · have hM : piece a≠3 := by omega
      have hH : ¬4≤piece a := by omega
      simpa only [hL,hM,hH,if_true,if_false,add_zero] using hLo a ha hL
    · by_cases hM : piece a=3
      · have hH : ¬4≤piece a := by omega
        simpa [hM] using hMid a ha hM
      · have hH : 4≤piece a := by omega
        simpa only [hL,hM,hH,if_true,if_false,zero_add] using hHi a ha hH
  apply (sum_le_sum he).trans_eq
  simp only [T,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]

#print axioms old_square_bound_three_piece_regimes
end
end JSP960.CriticalQuery.Predictable

