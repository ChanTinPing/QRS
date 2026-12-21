module

public import BookPrivateCavitySameMStaticObservedSpectralTrace
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Matrix
open Reservoir
variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
theorem trace_six_scale_window (a : W→ℝ) (D C : ℝ) (hD0 : 0≤D)
    (hD : ∀ i,|a i|≤D) (h6 : (∑ i,a i^6)≤C*D^6)
    (L : ℕ) (hL : 6≤L) :
    (∑ i,a i^L)≤C*D^L := by
  have hCoeff (i : W) : a i^L≤a i^6*D^(L-6) := by
    refine (le_abs_self (a i^L)).trans ?_
    rw [abs_pow]
    nth_rw 1 [←Nat.add_sub_of_le hL]
    rw [pow_add]
    have h6a : |a i|^6=a i^6 := by
      rw [show (6:ℕ)=2*3 by decide,pow_mul,pow_mul,sq_abs]
    rw [h6a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hD i) _) (by positivity)
  refine (Finset.sum_le_sum (fun i _=>hCoeff i)).trans ?_
  rw [←Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_right h6 (pow_nonneg hD0 (L-6))
  rw [mul_assoc,←pow_add,Nat.add_sub_of_le hL] at h
  exact h

theorem matrix_trace_six_scale_window (A : Matrix W W ℝ) (hA : A.IsHermitian) (D C : ℝ) (hD0 : 0≤D)
    (hD : ∀ x,∑ y,|A x y|≤D) (h6 : Matrix.trace (A^6)≤C*D^6)
    (L : ℕ) (hL : 6≤L) : Matrix.trace (A^L)≤C*D^L := by
  rw [trace_power_eq_spectral_sum A hA 6] at h6
  rw [trace_power_eq_spectral_sum A hA L]
  exact trace_six_scale_window _ D C hD0 (abs_eigenvalue_le_row_cap A hA D hD) h6 L hL

theorem actual_full_trace_from_sixth (A : W→W→Bool)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (D : ℕ)
    (hD : ∀ x,(fullNeighbors A x).card≤D) (C : ℝ)
    (h6 : ((Matrix.trace (frozenAdjMatrix (fullNeighbors A)^6):ℕ):ℝ)≤C*(D:ℝ)^6)
    (L : ℕ) (hL : 6≤L) :
    ((Matrix.trace (frozenAdjMatrix (fullNeighbors A)^L):ℕ):ℝ)≤C*(D:ℝ)^L := by
  classical
  let M := (Nat.castRingHom ℝ).mapMatrix (frozenAdjMatrix (fullNeighbors A))
  let G := staticBoolSimpleGraph A hs hl
  have hM (x y : W) : M x y=JSP960.CriticalQuery.FixedSample.forestAdjMatrix G x y :=
    real_frozenAdjMatrix_entry A hs hl x y
  have hM' (x y : W) : M x y=(if A x y then 1 else 0) := by
    rw [hM]
    cases h : A x y <;> simp [G,JSP960.CriticalQuery.FixedSample.forestAdjMatrix,staticBoolSimpleGraph,h]
  have hhM : M.IsHermitian := by
    ext x y
    simp [Matrix.conjTranspose_apply,hM',hs y x]
  have hDegrees (x : W) : (∑ y,|M x y|)≤D := by
    have hE : (∑ y,|M x y|)=((fullNeighbors A x).card:ℝ) := by
      rw [show (((fullNeighbors A x).card:ℕ):ℝ) = ∑ _y ∈ fullNeighbors A x,(1:ℝ) by simp]
      rw [fullNeighbors,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      cases h : A x y <;> simp [hM',h]
    rw [hE]
    exact_mod_cast hD x
  have hm (j : ℕ) : ((Matrix.trace (frozenAdjMatrix (fullNeighbors A)^j):ℕ):ℝ)=Matrix.trace (M^j) := by
    unfold M
    rw [←map_pow]
    simp [Matrix.trace,RingHom.mapMatrix_apply,Matrix.map_apply]
  rw [hm 6] at h6
  rw [hm L]
  exact matrix_trace_six_scale_window M hhM D C (by positivity) hDegrees h6 L hL
end JSP960.BookPrivateCavity.SameM
