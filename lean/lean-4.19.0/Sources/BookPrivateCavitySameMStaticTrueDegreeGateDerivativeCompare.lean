module

public import BookPrivateCavitySameMStaticTrueDegreeGateGrowth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

theorem degree_gate_abs_listsum_bound {I : Type*} (A : List I) (f g : I→ℝ) (ε : ℝ)
    (h : ∀ i∈A,|f i-g i|≤ε) :
    |(A.map f).sum-(A.map g).sum|≤(A.length:ℝ)*ε := by
  induction A with
  | nil => simp
  | cons i A ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    rw [show f i+(A.map f).sum-(g i+(A.map g).sum)=(f i-g i)+((A.map f).sum-(A.map g).sum) by ring]
    have hi := h i (by simp)
    have hh := ih (fun j hj=>h j (by simp [hj]))
    exact (abs_add_le _ _).trans ((add_le_add hi hh).trans_eq (by ring))

variable {ι : Type*} [DecidableEq ι]

theorem degree_gate_slope_abs_support (q r : Finset ι→ℝ) (A : List ι) (S : Finset ι)
    (a ε : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (h : ∀ B⊆S∪A.toFinset,|q B-r B|≤ε) :
    |degreeGateSlope q A S a-degreeGateSlope r A S a|≤(A.length:ℝ)*(2*ε) := by
  rw [degree_gate_slope_marked,degree_gate_slope_marked,
    ←degree_gate_one_mark_length A]
  apply degree_gate_abs_listsum_bound
  intro m hm
  have hPerm := degree_gate_one_mark_perm A m hm
  apply degree_gate_mean_abs_support _ _ _ _ _ _ ha ha1
  intro B hB
  have hM : m.1∈A.toFinset := List.mem_toFinset.mpr (hPerm.mem_iff.mp (by simp))
  have hR : m.2.toFinset⊆A.toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (hPerm.mem_iff.mp (by simp [List.mem_toFinset.mp hj]))
  have hB' : B⊆S∪A.toFinset := hB.trans (union_subset_union Subset.rfl hR)
  have hI : insert m.1 B⊆S∪A.toFinset := insert_subset (mem_union_right _ hM) hB'
  have h1 := abs_le.mp (h _ hI)
  have h2 := abs_le.mp (h _ hB')
  unfold degreeGateDelta
  exact abs_le.mpr ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩

theorem degree_gate_curv_abs_support (q r : Finset ι→ℝ) (A : List ι) (S : Finset ι)
    (a ε : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (h : ∀ B⊆S∪A.toFinset,|q B-r B|≤ε) :
    |degreeGateCurv q A S a-degreeGateCurv r A S a|≤(A.length.choose 2:ℝ)*(8*ε) := by
  rw [degree_gate_curv_marked,degree_gate_curv_marked,←mul_sub,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),←degree_gate_two_mark_length A]
  have hBound := degree_gate_abs_listsum_bound (degreeGateTwoMarks A)
    (fun m=>degreeGateMean (degreeGateDelta m.1 (degreeGateDelta m.2.1 q)) m.2.2 S a)
    (fun m=>degreeGateMean (degreeGateDelta m.1 (degreeGateDelta m.2.1 r)) m.2.2 S a)
    (4*ε) ?_
  · exact (mul_le_mul_of_nonneg_left hBound (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · intro m hm
    have hPerm := degree_gate_two_mark_perm A m hm
    apply degree_gate_mean_abs_support _ _ _ _ _ _ ha ha1
    intro B hB
    have h1M : m.1∈A.toFinset := List.mem_toFinset.mpr (hPerm.mem_iff.mp (by simp))
    have h2M : m.2.1∈A.toFinset := List.mem_toFinset.mpr (hPerm.mem_iff.mp (by simp))
    have hR : m.2.2.toFinset⊆A.toFinset := by
      intro j hj
      exact List.mem_toFinset.mpr (hPerm.mem_iff.mp (by simp [List.mem_toFinset.mp hj]))
    have hB' : B⊆S∪A.toFinset := hB.trans (union_subset_union Subset.rfl hR)
    have hI : insert m.1 B⊆S∪A.toFinset := insert_subset (mem_union_right _ h1M) hB'
    have hJ : insert m.2.1 B⊆S∪A.toFinset := insert_subset (mem_union_right _ h2M) hB'
    have hIJ : insert m.2.1 (insert m.1 B)⊆S∪A.toFinset :=
      insert_subset (mem_union_right _ h2M) hI
    have h0 := abs_le.mp (h _ hB')
    have h1 := abs_le.mp (h _ hI)
    have h2 := abs_le.mp (h _ hJ)
    have h12 := abs_le.mp (h _ hIJ)
    rw [degree_gate_delta_delta,degree_gate_delta_delta]
    exact abs_le.mpr ⟨by linarith only [h0.1,h1.2,h2.2,h12.1],by linarith only [h0.2,h1.1,h2.1,h12.2]⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
