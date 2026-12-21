module

public import TrueFourCycleNativeActualSuffixCatalogue
public import Mathlib.Data.Fintype.Card
@[expose] public section

/-! A fixed number of selected private words needs only one longest
common-prefix length per ordered pair to encode *all* repeated
logical marks. A reused gate is not a fresh row choice and cannot
generate an independent probability factor. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {A R : Type*}

def sharedPrivatePrefix (a b : List A) : Finset ℕ := by
  classical
  exact (Finset.range (min a.length b.length+1)).filter (fun k=>a.take k=b.take k)

theorem shared_private_prefix_zero (a b : List A) : 0∈sharedPrivatePrefix a b := by
  simp [sharedPrivatePrefix]

def commonPrivatePrefixLength (a b : List A) : ℕ :=
  (sharedPrivatePrefix a b).max' ⟨0,shared_private_prefix_zero a b⟩

theorem common_private_prefix_len_bound (a b : List A) :
    commonPrivatePrefixLength a b≤min a.length b.length := by
  classical
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp
    (Finset.max'_mem (sharedPrivatePrefix a b) _)).1)

theorem common_private_prefix_take_eq (a b : List A) :
    a.take (commonPrivatePrefixLength a b)=b.take (commonPrivatePrefixLength a b) := by
  classical
  exact (Finset.mem_filter.mp (Finset.max'_mem (sharedPrivatePrefix a b) _)).2

theorem private_prefix_equal_iff_le (a b : List A) {k : ℕ} (ha : k≤a.length) (hb : k≤b.length) :
    a.take k=b.take k ↔ k≤commonPrivatePrefixLength a b := by
  classical
  constructor
  · intro h
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_min ha hb)),h⟩)
  · intro h
    have he := congrArg (List.take k) (common_private_prefix_take_eq a b)
    simpa only [List.take_take,min_eq_left h] using he

def taggedPrivateSharedLength (a b : R×List A) : ℕ := by
  classical exact if a.1=b.1 then commonPrivatePrefixLength a.2 b.2 else 0

theorem tagged_private_word_prefix_coincides_exactly
    (a b : R×List A) (i j : ℕ)
    (hi : 0 < i) (_hj : 0 < j) (hA : i≤a.2.length) (hB : j≤b.2.length) :
    (a.1,a.2.take i)=(b.1,b.2.take j) ↔ i=j ∧ i≤taggedPrivateSharedLength a b := by
  classical
  constructor
  · intro h
    obtain ⟨hTag,hWord⟩ := Prod.mk.inj h
    have hLen : i=j := by
      simpa only [List.length_take,min_eq_left hA,min_eq_left hB] using congrArg List.length hWord
    subst j
    refine ⟨rfl,?_⟩
    unfold taggedPrivateSharedLength
    rw [if_pos hTag]
    exact (private_prefix_equal_iff_le _ _ hA hB).mp hWord
  · rintro ⟨rfl,h⟩
    have hTag : a.1=b.1 := by
      by_cases hNe : a.1=b.1
      · exact hNe
      · exfalso
        unfold taggedPrivateSharedLength at h
        rw [if_neg hNe] at h
        omega
    exact Prod.ext hTag ((private_prefix_equal_iff_le _ _ hA hB).mpr
      (by unfold taggedPrivateSharedLength at h; rwa [if_pos hTag] at h))

theorem tagged_private_overlap_matrix_code {K : Type*} [Fintype K] (D : ℕ)
    (W : K→R×List A) (hLen : ∀ i,(W i).2.length≤D) :
    ∃ C : K×K→Fin (D+1),∀ (i j : K) (u v : ℕ),
      0 < u → 0 < v → u≤(W i).2.length→v≤(W j).2.length→
      (((W i).1,(W i).2.take u)=((W j).1,(W j).2.take v) ↔
        u=v ∧ u≤(C (i,j)).val) := by
  classical
  let C : K×K→Fin (D+1) := fun ij=>
    ⟨taggedPrivateSharedLength (W ij.1) (W ij.2),Nat.lt_succ_of_le (by
      unfold taggedPrivateSharedLength
      split
      · exact (common_private_prefix_len_bound _ _).trans ((min_le_left _ _).trans (hLen _))
      · exact Nat.zero_le _)⟩
  exact ⟨C,fun i j u v hU hV hu hv=>tagged_private_word_prefix_coincides_exactly _ _ u v hU hV hu hv⟩

theorem tagged_private_overlap_matrix_count {K : Type*} [Fintype K] [DecidableEq K] (D : ℕ) :
    Fintype.card (K×K→Fin (D+1))=(D+1)^(Fintype.card K)^2 := by
  classical
  simp [Fintype.card_fun,pow_two]

end
end JSP960.TrueFourCycle

