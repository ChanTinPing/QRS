module

public import CriticalQueryActualLateNativeCyclicPGWPhysicalProfile
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2200000 in
theorem native_pgw_intensity_short_long_join (G : SimpleGraph V) (q μ : ℝ) (L : ℕ)
    (S B : ℝ) (hS : 0≤S)
    (hShort : ∀ k∈({4,5} : Finset ℕ),
      |q^k*(forestCoreCatalogLength G k).card-μ^k/(2*(k:ℝ))|≤S)
    (hLong : ∀ I ⊆ range (L+3), (∀ j∈I,5≤j) →
      (∑ j∈I,|q^(j+1)*(forestCoreCatalogLength G (j+1)).card-μ^(j+1)/(2*((j:ℝ)+1))|)≤B) :
    (∑ l : Fin L,|q^(l.val+4)*(forestCoreCatalogLength G (l.val+4)).card-nativeCyclicLengthIntensity μ l|)≤2*S+B := by
  let f (j : ℕ) := |q^(j+4)*(forestCoreCatalogLength G (j+4)).card-μ^(j+4)/(2*((j+4:ℕ):ℝ))|
  have he : (∑ l : Fin L,|q^(l.val+4)*(forestCoreCatalogLength G (l.val+4)).card-nativeCyclicLengthIntensity μ l|)=
      ∑ j∈range L,f j := Fin.sum_univ_eq_sum_range f L
  let P := (range L).filter (fun j=>j<2)
  let Q := (range L).filter (fun j=>¬j<2)
  have hP : P.card≤2 := by
    refine (card_le_card (show P⊆range 2 from fun j hj=>mem_range.mpr (mem_filter.mp hj).2)).trans_eq ?_
    simp
  have h0 : (∑ j∈P,f j)≤2*S := by
    refine (sum_le_sum (g:=fun _=>S) (fun j hj=>?_)).trans ?_
    · have hJ := (mem_filter.mp hj).2
      exact hShort (j+4) (by simp only [mem_insert,mem_singleton]; omega)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hS
  let I := Q.image (fun j=>j+3)
  have hI : I⊆range (L+3) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.add_lt_add_right (mem_range.mp (mem_filter.mp hk).1) 3)
  have hg : ∀ j∈I,5≤j := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hs := (mem_filter.mp hk).2
    omega
  have h1 : (∑ j∈Q,f j)≤B := by
    refine le_trans ?_ (hLong I hI hg)
    unfold I
    rw [sum_image (fun _ _ _ _ h=>Nat.add_right_cancel h)]
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    change f j=_
    unfold f
    rw [show j+3+1=j+4 by omega]
    push_cast
    rw [show (4:ℝ)=3+1 by norm_num,←add_assoc]
  rw [he,←sum_filter_add_sum_filter_not (s:=range L) (p:=fun j=>j<2)]
  exact add_le_add h0 h1

#print axioms native_pgw_intensity_short_long_join
end
end JSP960.CriticalQuery.FixedSample
