module

-- Unverified source: ordered matrix lift of the very same physical edge roster.
public import TrueFourCycleIndependentTwoSidedCompare
public import TrueFourCyclePrefixSignedGradientNative
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open Matrix Finset
open scoped BigOperators Classical
noncomputable section

def twoSidePhysicalMatrix (n : ℕ) (g : Graph) (f : CutEdge g→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun u v=>if h : u≠v ∧ canonicalEdge u.val v.val∈g.toFinset then f ⟨_,h.2⟩ else 0

theorem two_side_physical_matrix_diag (n : ℕ) (g : Graph) (f : CutEdge g→ℝ) (u : Fin n) :
    twoSidePhysicalMatrix n g f u u=0 := by simp [twoSidePhysicalMatrix]

theorem two_side_canonical_comm (a b : ℕ) : canonicalEdge a b=canonicalEdge b a := by
  simp only [canonicalEdge,min_comm,max_comm]

theorem two_side_physical_matrix_symm (n : ℕ) (g : Graph) (f : CutEdge g→ℝ) (u v : Fin n) :
    twoSidePhysicalMatrix n g f u v=twoSidePhysicalMatrix n g f v u := by
  unfold twoSidePhysicalMatrix
  by_cases h : u≠v ∧ canonicalEdge u.val v.val∈g.toFinset
  · have h' : v≠u ∧ canonicalEdge v.val u.val∈g.toFinset :=
      ⟨h.1.symm,by simpa only [two_side_canonical_comm u.val v.val] using h.2⟩
    rw [dite_eq_left h,dite_eq_left h']
    exact congrArg f (Subtype.ext (two_side_canonical_comm u.val v.val))
  · have h' : ¬(v≠u ∧ canonicalEdge v.val u.val∈g.toFinset) := by
      intro hp
      exact h ⟨hp.1.symm,by simpa only [two_side_canonical_comm u.val v.val] using hp.2⟩
    rw [dite_eq_right h,dite_eq_right h']

theorem two_side_physical_matrix_sub (n : ℕ) (g : Graph) (f k : CutEdge g→ℝ) :
    twoSidePhysicalMatrix n g (fun e=>f e-k e)=twoSidePhysicalMatrix n g f-twoSidePhysicalMatrix n g k := by
  ext u v
  rw [Matrix.sub_apply]
  unfold twoSidePhysicalMatrix
  by_cases h : u≠v ∧ canonicalEdge u.val v.val∈g.toFinset
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h,sub_zero]

abbrev TwoSideIncreasingPair (n : ℕ) (g : Graph) :=
  {uv : Fin n×Fin n // uv.1<uv.2 ∧ canonicalEdge uv.1.val uv.2.val∈g.toFinset}

def twoSideIncreasingEdge (n : ℕ) (g : Graph) : TwoSideIncreasingPair n g ↪ CutEdge g where
  toFun uv := ⟨canonicalEdge uv.val.1.val uv.val.2.val,uv.property.2⟩
  inj' := by
    intro u v h
    have ht := congrArg (fun e : CutEdge g=>e.val) h
    have hu : u.val.1.val≤u.val.2.val := u.property.1.le
    have hv : v.val.1.val≤v.val.2.val := v.property.1.le
    change canonicalEdge u.val.1.val u.val.2.val=canonicalEdge v.val.1.val v.val.2.val at ht
    simp only [canonicalEdge,min_eq_left hu,max_eq_right hu,min_eq_left hv,max_eq_right hv] at ht
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst ht)) (Fin.ext (congrArg Prod.snd ht)))

theorem two_side_inc_matrix_sum (n : ℕ) (g : Graph) (f : CutEdge g→ℝ) :
    (∑ u : Fin n,∑ v : Fin n, if u<v then |twoSidePhysicalMatrix n g f u v| else 0) =
      ∑ uv : TwoSideIncreasingPair n g,|f (twoSideIncreasingEdge n g uv)| := by
  let F (uv : Fin n×Fin n) := |twoSidePhysicalMatrix n g f uv.1 uv.2|
  let S (uv : Fin n×Fin n) := uv.1<uv.2 ∧ canonicalEdge uv.1.val uv.2.val∈g.toFinset
  have hFib (uv : TwoSideIncreasingPair n g) : F uv.val = |f (twoSideIncreasingEdge n g uv)| := by
    unfold F twoSidePhysicalMatrix twoSideIncreasingEdge
    exact congrArg abs (dite_eq_left ⟨ne_of_lt uv.property.1,uv.property.2⟩)
  have hSum : (∑ uv : TwoSideIncreasingPair n g, |f (twoSideIncreasingEdge n g uv)|) =
      ∑ uv : TwoSideIncreasingPair n g,F uv.val := Finset.sum_congr rfl (fun uv _=>(hFib uv).symm)
  have hSub : (∑ uv ∈ (Finset.univ : Finset (Fin n × Fin n)).filter S, F uv) =
      ∑ uv : TwoSideIncreasingPair n g, F uv.val :=
    Finset.sum_subtype (p := S) _ (fun uv => by simp) F
  rw [hSum, ← hSub, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : u<v
  · by_cases he : canonicalEdge u.val v.val∈g.toFinset
    · simp [F, huv, he]
    · simp [F, twoSidePhysicalMatrix, huv, he]
  · simp [huv]

theorem two_side_physical_matrix_mass_le (n : ℕ) (g : Graph) (f : CutEdge g→ℝ) :
    twoSideTotalMass (twoSidePhysicalMatrix n g f)≤2*(∑ e : CutEdge g,|f e|) := by
  let A := twoSidePhysicalMatrix n g f
  let G (u v : Fin n) := if u<v then |A u v| else 0
  have hSplit (u v : Fin n) : |A u v|=G u v+G v u := by
    rcases lt_trichotomy u v with h|h|h
    · simp only [G,ite_eq_left h,ite_eq_right (not_lt_of_ge h.le),add_zero]
    · subst v
      simp [G,A,two_side_physical_matrix_diag]
    · simp only [G,ite_eq_left h,ite_eq_right (not_lt_of_ge h.le),zero_add]
      exact congrArg abs (two_side_physical_matrix_symm n g f u v)
  have hLeft : (∑ u,∑ v,G u v)≤∑ e : CutEdge g,|f e| := by
    change (∑ u : Fin n,∑ v : Fin n,if u<v then |twoSidePhysicalMatrix n g f u v| else 0)≤_
    rw [two_side_inc_matrix_sum]
    let inc := twoSideIncreasingEdge n g
    have hMap := Finset.sum_map (Finset.univ : Finset (TwoSideIncreasingPair n g)) inc (fun e=>|f e|)
    rw [←hMap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _=>abs_nonneg _)
  unfold twoSideTotalMass twoSideRowMass
  change (∑ u,∑ v,|A u v|)≤_
  simp only [hSplit,Finset.sum_add_distrib]
  have hSwap : (∑ u,∑ v,G v u) = ∑ u,∑ v,G u v := Finset.sum_comm
  rw [hSwap,two_mul]
  exact add_le_add hLeft hLeft

#print axioms two_side_physical_matrix_mass_le
end
end JSP960.TrueFourCycle
