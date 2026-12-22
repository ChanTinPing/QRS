module

public import BookPrivateCavitySameMStaticObservedFarWeight
public import Mathlib.Analysis.Matrix.Spectrum
public import CriticalQueryTrueResidualForestSpectralProbability
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Matrix RealInnerProductSpace
open Reservoir
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem trace_power_from_large_value_count (a : W→ℝ) (D B : ℝ) (hD0 : 0≤D) (hB : 0≤B)
    (hD : ∀ i,|a i|≤D)
    (hUnique : ∀ i j,i≠j→ B< |a i|→ B< |a j|→False) (L : ℕ) :
    (∑ i,a i^L)≤D^L+(Fintype.card W:ℝ)*B^L := by
  classical
  by_cases he : ∃ i,B< |a i|
  · obtain ⟨i,hi⟩ := he
    have hsum := Finset.sum_erase_add (Finset.univ : Finset W) (fun j=>a j^L) (Finset.mem_univ i)
    rw [←hsum,add_comm (D^L)]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum (g:=fun _=>B^L) (fun j hj=>?_)).trans ?_
      · apply (le_abs_self _).trans
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt fun hh=>hUnique i j
          (Finset.mem_erase.mp hj).1.symm hi hh) _
      · simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (pow_nonneg hB _)
    · exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD _) _)
  · refine le_trans ?_ (le_add_of_nonneg_left (pow_nonneg hD0 _))
    calc
      _ ≤ ∑ _i : W,B^L := Finset.sum_le_sum (fun i _=>(le_abs_self _).trans (by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt fun hi=>he ⟨i,hi⟩) _))
      _ = _ := by simp [nsmul_eq_mul]

theorem spectral_rank_one_large_unique (A : Matrix W W ℝ) (hA : A.IsHermitian)
    (m B : ℝ) (hB : 0≤B)
    (hOp : ∀ f : W→ℝ,
      (∑ x,(∑ y,(A x y-m)*f y)^2)≤B^2*(∑ x,(f x)^2))
    (i j : W) (hij : i≠j) (hi : B< |hA.eigenvalues i|) (hj : B< |hA.eigenvalues j|) : False := by
  let v := hA.eigenvectorBasis
  let ai := hA.eigenvalues i
  let aj := hA.eigenvalues j
  let S := fun e : W=>∑ x,(v e) x
  obtain ⟨c,d,hcd,h0⟩ :
      ∃ c d : ℝ,(c≠0 ∨ d≠0) ∧ c*S i+d*S j=0 := by
    by_cases h : S i=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
    · exact ⟨S j,-S i,Or.inr (neg_ne_zero.mpr h),by ring⟩
  let x : EuclideanSpace ℝ W := c • v i+d • v j
  let y : EuclideanSpace ℝ W := (c*ai) • v i+(d*aj) • v j
  have hOrth : ⟪v i,v j⟫ = 0 := v.orthonormal.2 hij
  have hs : ∑ u,x u=0 := by
    simpa only [x,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,←Finset.mul_sum,S] using h0
  have hAxy : (A *ᵥ ⇑x)=⇑y := by
    change A *ᵥ (c • ⇑(v i) + d • ⇑(v j)) = (c*ai) • ⇑(v i) + (d*aj) • ⇑(v j)
    have hI := hA.mulVec_eigenvectorBasis i
    have hJ := hA.mulVec_eigenvectorBasis j
    change A *ᵥ ⇑(v i) = ai • ⇑(v i) at hI
    change A *ᵥ ⇑(v j) = aj • ⇑(v j) at hJ
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,hI,hJ,smul_smul]
  have hOpxy : ‖y‖^2≤B^2*‖x‖^2 := by
    have h := hOp (⇑x)
    have hg (u : W) : (∑ w,(A u w-m)*x w)=y u := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,mul_zero,sub_zero]
      exact congrFun hAxy u
    change (∑ u,(∑ w,(A u w-m)*x w)^2)≤B^2*(∑ u,(x u)^2) at h
    simp_rw [hg] at h
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hn (a b : ℝ) : ‖a • v i+b • v j‖^2=a^2+b^2 := by
    have hp : ⟪a • v i,b • v j⟫=0 := by
      rw [real_inner_smul_left,real_inner_smul_right,hOrth,mul_zero,mul_zero]
    have hh := @norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ℝ _ _ _ _ (a • v i) (b • v j) hp
    simp only [norm_smul,Real.norm_eq_abs,v.orthonormal.1,mul_one] at hh
    rw [pow_two,pow_two,pow_two,hh,←pow_two,←pow_two,sq_abs,sq_abs]
    ring
  have hI : B^2<ai^2 := by nlinarith [abs_nonneg ai,sq_abs ai]
  have hJ : B^2<aj^2 := by nlinarith [abs_nonneg aj,sq_abs aj]
  change ‖(c*ai) • v i+(d*aj) • v j‖^2≤B^2*‖c • v i+d • v j‖^2 at hOpxy
  rw [hn,hn,mul_pow,mul_pow,mul_add] at hOpxy
  rcases hcd with hc | hd
  · have H := mul_lt_mul_of_pos_left hI (sq_pos_of_ne_zero hc)
    have H' := mul_le_mul_of_nonneg_left hJ.le (sq_nonneg d)
    nlinarith
  · have H := mul_lt_mul_of_pos_left hJ (sq_pos_of_ne_zero hd)
    have H' := mul_le_mul_of_nonneg_left hI.le (sq_nonneg c)
    nlinarith

theorem abs_eigenvalue_le_row_cap (A : Matrix W W ℝ) (hA : A.IsHermitian) (D : ℝ)
    (hD : ∀ x,∑ y,|A x y|≤D) (i : W) : |hA.eigenvalues i|≤D := by
  classical
  let v := hA.eigenvectorBasis i
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset W) (fun x=>|v x|)
    ⟨i,Finset.mem_univ _⟩
  have hj0 : 0< |v j| := by
    by_contra h
    have hAll (x : W) : v x=0 :=
      abs_eq_zero.mp (le_antisymm ((hj x (Finset.mem_univ x)).trans (le_of_not_gt h)) (abs_nonneg _))
    have hNorm : ‖v‖^2=0 := by simp [PiLp.norm_sq_eq_of_L2,hAll]
    have hN : ‖v‖=1 := hA.eigenvectorBasis.orthonormal.1 i
    rw [hN] at hNorm
    norm_num at hNorm
  apply le_of_mul_le_mul_right _ hj0
  calc
    _ = |(A *ᵥ ⇑v) j| := by
      rw [show A *ᵥ ⇑v = _ from hA.mulVec_eigenvectorBasis i]
      simp [abs_mul,v]
    _ ≤ ∑ x,|A j x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x,|A j x| * |v j| := Finset.sum_le_sum fun x hx=>by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hj x hx) (abs_nonneg _)
    _ = (∑ x,|A j x|)*|v j| := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hD j) (abs_nonneg _)

theorem trace_power_eq_spectral_sum (A : Matrix W W ℝ) (hA : A.IsHermitian) (L : ℕ) :
    Matrix.trace (A^L)=∑ i,hA.eigenvalues i^L := by
  let U := (hA.eigenvectorUnitary : Matrix W W ℝ)
  let D := Matrix.diagonal hA.eigenvalues
  have hD : A=U*D*star U := by simpa only [U,D,Function.comp_def,RCLike.ofReal_real_eq_id] using! hA.spectral_theorem
  have hU : star U*U=1 := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.2
  have hU' : U*star U=1 := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.2
  have hPow (j : ℕ) : A^j=U*D^j*star U := by
    induction j with
    | zero => simp [hU']
    | succ j ih =>
      rw [pow_succ,ih,hD,pow_succ]
      simp only [Matrix.mul_assoc,←Matrix.mul_assoc (star U),hU,Matrix.one_mul]
  rw [hPow,Matrix.trace_mul_cycle,hU,Matrix.one_mul]
  simp [D,Matrix.diagonal_pow,Matrix.trace_diagonal,Pi.pow_apply]

theorem spectral_trace_window (A : Matrix W W ℝ) (hA : A.IsHermitian)
    (m D B : ℝ) (hD0 : 0≤D) (hB : 0≤B)
    (hD : ∀ x,∑ y,|A x y|≤D)
    (hOp : ∀ f : W→ℝ, (∑ x,(∑ y,(A x y-m)*f y)^2)≤B^2*(∑ x,(f x)^2))
    (L : ℕ) :
    Matrix.trace (A^L)≤D^L+(Fintype.card W:ℝ)*B^L := by
  rw [trace_power_eq_spectral_sum A hA]
  exact trace_power_from_large_value_count _ _ _ hD0 hB (abs_eigenvalue_le_row_cap A hA D hD)
    (spectral_rank_one_large_unique A hA m B hB hOp) L

theorem spectral_trace_window_uniform (A : Matrix W W ℝ) (hA : A.IsHermitian)
    (m D B : ℝ) (hD0 : 0<D) (hB : 0≤B)
    (hD : ∀ x,∑ y,|A x y|≤D)
    (hOp : ∀ f : W→ℝ, (∑ x,(∑ y,(A x y-m)*f y)^2)≤B^2*(∑ x,(f x)^2))
    (L₀ : ℕ) (hBD : B≤D) (hL₀ : (Fintype.card W:ℝ)*(B/D)^L₀≤1)
    (L : ℕ) (hL : L₀≤L) :
    Matrix.trace (A^L)≤2*D^L := by
  have hq : B/D≤1 := (div_le_one hD0).mpr hBD
  have hq0 : 0≤B/D := div_nonneg hB hD0.le
  have hQ : (Fintype.card W:ℝ)*(B/D)^L≤1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq hL) (Nat.cast_nonneg _)).trans hL₀
  have hh := mul_le_mul_of_nonneg_right hQ (pow_nonneg hD0.le L)
  rw [one_mul,div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hD0.ne')] at hh
  have h := spectral_trace_window A hA m D B hD0.le hB hD hOp L
  linarith

open JSP960.CriticalQuery.FixedSample

def staticBoolSimpleGraph (A : W→W→Bool) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) :
    SimpleGraph W where
  Adj x y := A x y=true
  symm := ⟨fun x y h => (hs y x).trans h⟩
  loopless := ⟨fun x h => Bool.false_ne_true ((hl x).symm.trans h)⟩

theorem real_frozenAdjMatrix_entry (A : W→W→Bool) (hs : ∀ x y,A x y=A y x)
    (hl : ∀ x,A x x=false) (x y : W) :
    ((Nat.castRingHom ℝ).mapMatrix (frozenAdjMatrix (fullNeighbors A))) x y =
      forestAdjMatrix (staticBoolSimpleGraph A hs hl) x y := by
  classical
  cases h : A x y <;>
    simp [RingHom.mapMatrix_apply,Matrix.map_apply,frozenAdjMatrix,fullNeighbors,
      forestAdjMatrix,staticBoolSimpleGraph,h]

theorem actual_full_trace_from_centered_square (A : W→W→Bool)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (D : ℕ) (hD0 : 0<D)
    (hD : ∀ x,(fullNeighbors A x).card≤D) (Bsq : ℝ) (hB : 0≤Bsq)
    (hOp : forestSpectralOpOK Finset.univ (staticBoolSimpleGraph A hs hl) Bsq)
    (L₀ : ℕ) (hBD : Real.sqrt Bsq≤D) (hL₀ : (Fintype.card W:ℝ)*(Real.sqrt Bsq/D)^L₀≤1)
    (L : ℕ) (hL : L₀≤L) :
    ((Matrix.trace (frozenAdjMatrix (fullNeighbors A)^L):ℕ):ℝ)≤2*(D:ℝ)^L := by
  classical
  let M := (Nat.castRingHom ℝ).mapMatrix (frozenAdjMatrix (fullNeighbors A))
  let G := staticBoolSimpleGraph A hs hl
  have hM (x y : W) : M x y=forestAdjMatrix G x y := real_frozenAdjMatrix_entry A hs hl x y
  have hM' (x y : W) : M x y=(if A x y then 1 else 0) := by
    rw [hM]
    cases h : A x y <;> simp [G,forestAdjMatrix,staticBoolSimpleGraph,h]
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
  have hOp' (f : W→ℝ) :
      (∑ x,(∑ y,(M x y-forestActualMeanDegree Finset.univ G/(Fintype.card W:ℝ))*f y)^2)≤
        (Real.sqrt Bsq)^2*(∑ x,(f x)^2) := by
    rw [Real.sq_sqrt hB]
    simpa only [hM,forestSpectralOpOK,forestSq,forestKernelApply,Finset.card_univ] using hOp f
  have h := spectral_trace_window_uniform M hhM _ (D:ℝ) (Real.sqrt Bsq)
    (by exact_mod_cast hD0) (Real.sqrt_nonneg _) hDegrees hOp' L₀ hBD hL₀ L hL
  have hm : ((Matrix.trace (frozenAdjMatrix (fullNeighbors A)^L):ℕ):ℝ)=Matrix.trace (M^L) := by
    unfold M
    rw [←map_pow]
    simp [Matrix.trace,RingHom.mapMatrix_apply,Matrix.map_apply]
  exact hm ▸ h

theorem trace_window_numeric_power (n q γ : ℝ) (hn : 1≤n) (hq : 0≤q)
    (hγ : 0≤γ) (hq' : q≤n^(-γ)) (L₀ : ℕ) (hL₀ : 1≤γ*(L₀:ℝ)) :
    q≤1 ∧ n*q^L₀≤1 := by
  have hn0 : 0≤n := by linarith
  refine ⟨hq'.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hγ)),?_⟩
  calc
    _ ≤ n*(n^(-γ))^L₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' _) hn0
    _ = n*(n^(-γ*(L₀:ℝ))) := by rw [Real.rpow_mul hn0,Real.rpow_natCast]
    _ ≤ n*n^(-1:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hn0
    _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ (by linarith)]

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actualStatic_trace_window_of_operator_rate {k : ℕ} (G : StaticParityGraphType V k)
    (D : ℕ) (hD0 : 0<D) (hD : ∀ x,(fullNeighbors G.1 x).card≤D)
    (Bsq γ : ℝ) (hB : 0≤Bsq) (hγ : 0≤γ)
    (hOp : forestSpectralOpOK Finset.univ (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1) Bsq)
    (hRate : Real.sqrt Bsq/(D:ℝ)≤(Fintype.card (V⊕Bool):ℝ)^(-γ))
    (L₀ : ℕ) (hL₀ : 1≤γ*(L₀:ℝ)) (L : ℕ) (hL : L₀≤L) :
    ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^L):ℕ):ℝ)≤2*(D:ℝ)^L := by
  have hN : (1:ℝ)≤Fintype.card (V⊕Bool) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (V⊕Bool) from ⟨Sum.inr true⟩)
  have hD' : (0:ℝ)<D := by exact_mod_cast hD0
  have hn := trace_window_numeric_power _ _ _ hN (div_nonneg (Real.sqrt_nonneg _) hD'.le) hγ hRate L₀ hL₀
  exact actual_full_trace_from_centered_square G.1 G.2.1 G.2.2.1 D hD0 hD Bsq hB hOp L₀
    ((div_le_one hD').mp hn.1) hn.2 L hL

end JSP960.BookPrivateCavity.SameM
