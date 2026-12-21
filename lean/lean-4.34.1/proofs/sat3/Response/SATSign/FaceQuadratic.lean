module

public import Response.SATSign.FaceMaximizers
@[expose] public section

namespace Response.SATSign
open Set Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def bilinearRows (A : ι → ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i,∑ j,A i j*u i*v j

noncomputable def rowResponse (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j,A i j*x j

noncomputable def faceScore (A : ι → ι → ℝ) (L : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  bilinearRows A x x - ∑ i,L i (x i)

omit [DecidableEq ι] in
theorem bilinearRows_symm (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (u v : ι → ℝ) : bilinearRows A u v=bilinearRows A v u := by
  unfold bilinearRows
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [hs i j]
  ring

omit [DecidableEq ι] in
theorem bilinearRows_split (A : ι → ι → ℝ) (x u : ι → ℝ) :
    bilinearRows A (x+u) (x+u) =
      bilinearRows A x x + bilinearRows A x u + bilinearRows A u x + bilinearRows A u u := by
  simp only [bilinearRows,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  abel

theorem bilinearRows_single (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) (d : ℝ) :
    bilinearRows A (Pi.single i d) x = d*rowResponse A x i := by
  unfold bilinearRows rowResponse
  have h (k : ι) : (∑ j,A k j*(Pi.single (M := fun _ : ι => ℝ) i d) k*x j) =
      if k=i then (∑ j,A i j*d*x j) else 0 := by
    by_cases hk : k=i
    · subst k
      simp
    · simp [hk]
  simp_rw [h]
  rw [sum_ite_eq',ite_eq_left (Finset.mem_univ i),mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem rowResponse_single (A : ι → ι → ℝ) (i : ι) (d : ℝ) :
    rowResponse A (Pi.single i d) i = A i i*d := by
  simp [rowResponse,Pi.single_apply,mul_ite]

omit [Fintype ι] in
theorem update_add_single (x : ι → ℝ) (i : ι) (t : ℝ) :
    Function.update x i t = x+Pi.single i (t-x i) := by
  funext j
  by_cases h : j=i
  · subst j
    simp
  · simp [h]

theorem bilinearRows_update (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (x : ι → ℝ) (i : ι) (t : ℝ) :
    bilinearRows A (Function.update x i t) (Function.update x i t) =
      bilinearRows A x x+2*(t-x i)*rowResponse A x i + A i i*(t-x i)^2 := by
  rw [update_add_single,bilinearRows_split,bilinearRows_symm A hs x (Pi.single i (t-x i))]
  simp only [bilinearRows_single,rowResponse_single]
  ring

theorem penalty_update (L : ι → ℝ → ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    (∑ j,L j (Function.update x i t j)) = (∑ j,L j (x j)) - L i (x i)+L i t := by
  have h : (∑ j ∈ univ.erase i,L j (Function.update x i t j)) = ∑ j ∈ univ.erase i,L j (x j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← sum_erase_add _ _ (Finset.mem_univ i),← sum_erase_add _ _ (Finset.mem_univ i)]
  simp [h]

/-- Exact real one-coordinate derivative for the signed certificate matrix.
The diagonal term has zero derivative at the old vector. -/
theorem faceScore_slice_deriv (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (L : ι → ℝ → ℝ) (x : ι → ℝ) (i : ι) {d : ℝ}
    (hL : HasDerivAt (L i) d (x i)) :
    HasDerivAt (oneCoordinate (faceScore A L) x i) (2*rowResponse A x i-d) (x i) := by
  have h1 := (hasDerivAt_id (x i)).sub_const (x i)
  have h2 := ((h1.const_mul (2:ℝ)).mul_const (rowResponse A x i))
  have h4 := ((h1.pow 2).const_mul (A i i))
  have h5 := (h2.const_add (bilinearRows A x x-(∑ j,L j (x j))+L i (x i))).add h4
  have h6 := h5.sub hL
  convert h6 using 1
  · funext t
    simp only [oneCoordinate,faceScore,bilinearRows_update A hs,penalty_update,id_eq,Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    ring
  · norm_num [id_eq]

noncomputable def rowUpper (A : ι → ι → ℝ) (l u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j,max (A i j*l j) (A i j*u j)

noncomputable def rowLower (A : ι → ι → ℝ) (l u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j,min (A i j*l j) (A i j*u j)

omit [DecidableEq ι] in
theorem rowBounds (A : ι → ι → ℝ) {l u x : ι → ℝ} (hx : x∈realBox l u) (i : ι) :
    rowLower A l u i≤rowResponse A x i ∧ rowResponse A x i≤rowUpper A l u i := by
  rw [mem_realBox] at hx
  have h (j : ι) : min (A i j*l j) (A i j*u j)≤A i j*x j ∧
      A i j*x j≤max (A i j*l j) (A i j*u j) := by
    by_cases hp : 0≤A i j
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx j).1 hp),
      (mul_le_mul_of_nonneg_left (hx j).2 hp).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hx j).2 (le_of_not_ge hp)),
      (mul_le_mul_of_nonpos_left (hx j).1 (le_of_not_ge hp)).trans (le_max_left _ _)⟩
  exact ⟨sum_le_sum (fun j _ => (h j).1),sum_le_sum (fun j _ => (h j).2)⟩

/-- A certificate step for an arbitrary signed symmetric matrix. Compare the
endpoint derivatives on the *previous* box, then perform all coordinate
changes together. Non-strict certified derivatives suffice when strictly
increasing on each coordinate. -/
theorem faceScore_tighten (A : ι → ι → ℝ) (hs : ∀ i j,A i j=A j i)
    (L LD : ι → ℝ → ℝ) {l u l' u' x : ι → ℝ}
    (hx : x∈realBox l u) (hm : IsMaxOn (faceScore A L) (realBox l u) x)
    (hl : ∀ i,l i≤l' i) (hu : ∀ i,u' i≤u i) (hlu : ∀ i,l' i≤u' i)
    (hD : ∀ i, HasDerivAt (L i) (LD i (x i)) (x i))
    (hMono : ∀ i, StrictMonoOn (LD i) (Icc (l i) (u i)))
    (hLo : ∀ i, l i=l' i ∨ LD i (l' i)≤2*rowLower A l u i)
    (hHi : ∀ i, u i=u' i ∨ 2*rowUpper A l u i≤LD i (u' i)) :
    x∈realBox l' u' ∧ IsMaxOn (faceScore A L) (realBox l' u') x := by
  have hX := mem_realBox.mp hx
  refine tighten_realBox hx hm hl hu hlu (fun i => 2*rowResponse A x i-LD i (x i))
    (fun i => faceScore_slice_deriv A hs L x i (hD i)) ?_ ?_
  · intro i hi
    rcases hHi i with he|hb
    · exact False.elim (not_lt_of_ge (he ▸ (hX i).2) hi)
    · have hU : u' i∈Icc (l i) (u i) := ⟨(hl i).trans (hlu i),hu i⟩
      have h := hMono i hU (hX i) hi
      linarith only [h,hb,(rowBounds A hx i).2]
  · intro i hi
    rcases hLo i with he|hb
    · exact False.elim (not_lt_of_ge (he ▸ (hX i).1) hi)
    · have hL : l' i∈Icc (l i) (u i) := ⟨hl i,(hlu i).trans (hu i)⟩
      have h := hMono i (hX i) hL hi
      linarith only [h,hb,(rowBounds A hx i).1]

end Response.SATSign
