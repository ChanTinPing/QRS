module

public import BookPrivateCavityBFLForwardEigenmix
@[expose] public section

namespace JSP960.BookPrivateCavity
open scoped BigOperators
variable {R : Type*} [Fintype R]

private theorem unit_rescale (v : EuclideanSpace ℝ R) (hv : v≠0) :
    ‖‖v‖⁻¹ • v‖=1 := by
  have h : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

private theorem rayleigh_global_of_unit_max (A : EucOp R)
    {ell : ℝ}
    (h : ∀ v : EuclideanSpace ℝ R, ‖v‖=1 → (inner ℝ v (A v):ℝ) ≤ ell) :
    ∀ v : EuclideanSpace ℝ R, (inner ℝ v (A v):ℝ) ≤ ell*‖v‖^2 := by
  intro v
  by_cases hv : v=0
  · simp [hv]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hh := h (‖v‖⁻¹ • v) (unit_rescale v hv)
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at hh
    have he : ‖v‖⁻¹*(‖v‖⁻¹*(inner ℝ v (A v):ℝ)) =
        (inner ℝ v (A v):ℝ)/‖v‖^2 := by ring
    rw [he] at hh
    exact (div_le_iff₀ (sq_pos_of_pos hn)).mp hh

theorem symmetric_rayleigh_max_eigen (A : EucOp R) (hA : cavitySymmetric A)
    (z : EuclideanSpace ℝ R) (hz : ‖z‖=1)
    (h : ∀ v : EuclideanSpace ℝ R, ‖v‖=1 → (inner ℝ v (A v):ℝ) ≤ inner ℝ z (A z)) :
    A z = (inner ℝ z (A z):ℝ) • z := by
  let ell : ℝ := inner ℝ z (A z)
  let w := A z - ell • z
  have hZ : (inner ℝ z z : ℝ)=1 := by rw [real_inner_self_eq_norm_sq,hz]; norm_num
  have hzW : (inner ℝ z w : ℝ)=0 := by
    simp only [w,inner_sub_right,real_inner_smul_right,hZ,mul_one]
    exact sub_self _
  have hwZ : (inner ℝ w z : ℝ)=0 := by rwa [real_inner_comm]
  have hWA : (inner ℝ w (A z):ℝ)=‖w‖^2 := by
    rw [show A z = w+ell • z by dsimp [w]; abel,inner_add_right,
      real_inner_smul_right,hwZ,mul_zero,add_zero,real_inner_self_eq_norm_sq]
  have hzA : (inner ℝ z (A w):ℝ)=‖w‖^2 := by rw [hA z w,real_inner_comm,hWA]
  have hglob := rayleigh_global_of_unit_max A h
  have hpoly (t : ℝ) : 2*t*‖w‖^2+t^2*((inner ℝ w (A w):ℝ)-ell*‖w‖^2) ≤ 0 := by
    have hh := hglob (z+t • w)
    rw [show ‖z+t • w‖^2 = 1+t^2*‖w‖^2 by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        hZ,hzW,hwZ,mul_zero,add_zero,zero_add,real_inner_self_eq_norm_sq]
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]] at hh
    simp only [map_add,map_smul,inner_add_right,inner_add_left,real_inner_smul_right,
      real_inner_smul_left,hzA,hWA] at hh
    change ell + t*‖w‖^2 + (t*‖w‖^2+t*(t*(inner ℝ w (A w):ℝ))) ≤
      ell*(1+t^2*‖w‖^2) at hh
    linarith only [hh]
  by_contra hn
  have hw : w≠0 := fun he => hn (sub_eq_zero.mp he)
  have hW : 0 < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  let C := (inner ℝ w (A w):ℝ)-ell*‖w‖^2
  let t := ‖w‖^2/(|C|+1)
  have ht : 0 < t := div_pos hW (by positivity)
  have hsmall : t*|C| < ‖w‖^2 := by
    have hm : |C| < |C|+1 := by linarith
    calc
      _ < t*(|C|+1) := mul_lt_mul_of_pos_left hm ht
      _ = _ := by dsimp [t]; field_simp [show |C|+1≠0 by positivity]
  have hc : -(t*|C|) ≤ t*C := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le C) ht.le
  have hpos : 0 < t*(2*‖w‖^2+t*C) := mul_pos ht (by linarith only [hW,hsmall,hc])
  have h := hpoly t
  change 2*t*‖w‖^2+t^2*C ≤ 0 at h
  nlinarith only [hpos,h]

theorem symmetric_unit_rayleigh_top (A : EucOp R)
    (hA : cavitySymmetric A) (u : EuclideanSpace ℝ R) (hu : ‖u‖=1) :
    ∃ z : EuclideanSpace ℝ R, ∃ ell : ℝ, ‖z‖=1 ∧
      A z=ell • z ∧ (∀ w : EuclideanSpace ℝ R, (inner ℝ w (A w):ℝ) ≤ ell*‖w‖^2) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ R) 1
  have hC : IsCompact S := isCompact_sphere _ _
  have hMem (v : EuclideanSpace ℝ R) : v ∈ S ↔ ‖v‖=1 := by simp [S]
  have hF : Continuous (fun w : EuclideanSpace ℝ R => (inner ℝ w (A w):ℝ)) :=
    continuous_id.inner A.continuous
  obtain ⟨z,hz,hmax⟩ := hC.exists_isMaxOn ⟨u,(hMem u).mpr hu⟩ hF.continuousOn
  have hU (v : EuclideanSpace ℝ R) (hv : ‖v‖=1) :
      (inner ℝ v (A v):ℝ) ≤ inner ℝ z (A z) := hmax ((hMem v).mpr hv)
  exact ⟨z,inner ℝ z (A z),(hMem z).mp hz,
    symmetric_rayleigh_max_eigen A hA z ((hMem z).mp hz) hU, rayleigh_global_of_unit_max A hU⟩

end JSP960.BookPrivateCavity



namespace JSP960.BookPrivateCavity
open scoped BigOperators
variable {R : Type*} [Fintype R]

theorem symmetric_norm_from_rayleigh (A : EucOp R) (hA : cavitySymmetric A)
    {eps : ℝ} (hE : 0 ≤ eps)
    (h : ∀ v : EuclideanSpace ℝ R, |(inner ℝ v (A v):ℝ)| ≤ eps*‖v‖^2) :
    ‖A‖ ≤ eps := by
  have hPair (x y : EuclideanSpace ℝ R) :
      (4:ℝ)*(inner ℝ y (A x):ℝ) ≤ 2*eps*(‖x‖^2+‖y‖^2) := by
    have hQ₁ := (abs_le.mp (h (x+y))).2
    have hQ₂ := (abs_le.mp (h (x-y))).1
    have hN : ‖x+y‖^2+‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
      simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right]
      ring
    simp only [map_add,inner_add_left,inner_add_right,hA x y] at hQ₁
    simp only [map_sub,inner_sub_left,inner_sub_right,hA x y] at hQ₂
    rw [← real_inner_comm (A x) y] at hQ₁ hQ₂
    calc
      _ ≤ eps*(‖x+y‖^2+‖x-y‖^2) := by nlinarith only [hQ₁,hQ₂]
      _ = _ := by rw [hN]; ring
  have hUnit (x : EuclideanSpace ℝ R) (hx : ‖x‖=1) : ‖A x‖≤eps := by
    by_cases hz : A x=0
    · simpa [hz] using hE
    · let y := ‖A x‖⁻¹ • A x
      have hN := norm_pos_iff.mpr hz
      have hy : ‖y‖=1 := by
        unfold y
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
      have hI : (inner ℝ y (A x):ℝ)=‖A x‖ := by
        unfold y
        rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
        field_simp [hN.ne']

      have hh := hPair x y
      rw [hx,hy,hI] at hh
      linarith only [hh]
  apply ContinuousLinearMap.opNorm_le_bound _ hE
  intro x
  by_cases hx : x=0
  · simp [hx]
  · have hN := norm_pos_iff.mpr hx
    have hxU : ‖‖x‖⁻¹ • x‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
    have hh := hUnit _ hxU
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),← div_eq_inv_mul] at hh
    exact (div_le_iff₀ hN).mp hh

private theorem square_rank_projection_rayleigh (u v : EuclideanSpace ℝ R) :
    (inner ℝ v (averageProjection u v):ℝ) = (inner ℝ u v:ℝ)^2 := by
  rw [averageProjection_apply,real_inner_smul_right,real_inner_comm v u,pow_two]

private theorem rank_one_rayleigh_corridor (A : EucOp R)
    (u : EuclideanSpace ℝ R) {eps : ℝ} (hA : ‖A-averageProjection u‖ ≤ eps)
    (v : EuclideanSpace ℝ R) :
    |(inner ℝ v (A v):ℝ)-(inner ℝ u v:ℝ)^2| ≤ eps*‖v‖^2 := by
  rw [← square_rank_projection_rayleigh,← inner_sub_right,
    ← sub_apply,← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  have hh := ((A-averageProjection u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)

theorem rank_one_exact_gap (A : EucOp R) (hSym : cavitySymmetric A)
    (u z : EuclideanSpace ℝ R) (hu : ‖u‖=1) (hz : ‖z‖=1)
    {eps ell : ℝ} (hE : 0 ≤ eps) (hEs : eps < 1/2)
    (hCorr : ‖A-averageProjection u‖ ≤ eps)
    (hEig : A z=ell • z)
    (hMax : ∀ v : EuclideanSpace ℝ R, (inner ℝ v (A v):ℝ) ≤ ell*‖v‖^2) :
    1-eps ≤ ell ∧
    1-2*eps ≤ (inner ℝ u z:ℝ)^2 ∧
    ‖A-ell•averageProjection z‖≤eps := by
  have hZu : (inner ℝ u u:ℝ)=1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hZz : (inner ℝ z z:ℝ)=1 := by rw [real_inner_self_eq_norm_sq,hz]; norm_num
  have hLead : 1-eps ≤ ell := by
    have h := (abs_le.mp (rank_one_rayleigh_corridor A u hCorr u)).1
    have hm := hMax u
    simp only [hu,hZu,one_pow,mul_one] at h hm
    linarith only [h,hm]
  have hFormZ : (inner ℝ z (A z):ℝ)=ell := by rw [hEig,real_inner_smul_right,hZz,mul_one]
  have hDot : 1-2*eps ≤ (inner ℝ u z:ℝ)^2 := by
    have h := (abs_le.mp (rank_one_rayleigh_corridor A u hCorr z)).2
    rw [hFormZ,hz,one_pow,mul_one] at h
    linarith only [hLead,h]
  have hC : (inner ℝ u z:ℝ) ≠ 0 := by
    intro he
    rw [he,zero_pow (by norm_num : (2:ℕ)≠0)] at hDot
    linarith only [hDot,hEs]
  have hOrth (w : EuclideanSpace ℝ R) (hW : (inner ℝ z w : ℝ)=0) :
      |(inner ℝ w (A w):ℝ)| ≤ eps*‖w‖^2 := by
    have hlow := (abs_le.mp (rank_one_rayleigh_corridor A u hCorr w)).1
    apply abs_le.mpr
    constructor
    · linarith only [hlow,sq_nonneg (inner ℝ u w:ℝ)]
    · let a : ℝ := inner ℝ u z
      let b : ℝ := inner ℝ u w
      let v := a • w - b • z
      have hv : (inner ℝ u v:ℝ)=0 := by
        simp only [v,inner_sub_right,real_inner_smul_right]
        change a*b-b*a=0
        ring
      have hB := (abs_le.mp (rank_one_rayleigh_corridor A u hCorr v)).2
      rw [hv,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero] at hB
      have hwZ : (inner ℝ w z:ℝ)=0 := by rwa [real_inner_comm]
      have hZa : (inner ℝ w (A z):ℝ)=0 := by rw [hEig,real_inner_smul_right,hwZ,mul_zero]
      have hWz : (inner ℝ z (A w):ℝ)=0 := by rw [hSym,real_inner_comm,hZa]
      have hn : ‖v‖^2=a^2*‖w‖^2+b^2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v,inner_sub_left,inner_sub_right,real_inner_smul_left,
          real_inner_smul_right,hW,hwZ,real_inner_self_eq_norm_sq]
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,hz,one_pow,mul_one]
        ring
      have hq : (inner ℝ v (A v):ℝ)=a^2*(inner ℝ w (A w):ℝ)+b^2*ell := by
        simp only [v,map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
          real_inner_smul_right,hZa,hWz,hFormZ]
        ring
      rw [hn,hq] at hB
      have he := mul_nonneg (sq_nonneg b) (show 0 ≤ ell-eps by linarith only [hLead,hEs])
      have hl : a^2*(inner ℝ w (A w):ℝ) ≤ a^2*(eps*‖w‖^2) := by linarith only [hB,he]
      exact le_of_mul_le_mul_left hl (sq_pos_of_ne_zero hC)
  refine ⟨hLead,hDot,?_⟩
  let B := A-ell•averageProjection z
  have hS : cavitySymmetric B := by
    intro x y
    change (inner ℝ x (A y - ell • averageProjection z y) : ℝ) =
      inner ℝ (A x - ell • averageProjection z x) y
    simp only [
      averageProjection_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,hSym x y,real_inner_comm x z]
    ring
  apply symmetric_norm_from_rayleigh B hS hE
  intro x
  let v := x-(inner ℝ z x:ℝ)•z
  have hV : (inner ℝ z v:ℝ)=0 := by
    simp only [v,inner_sub_right,real_inner_smul_right,hZz,mul_one,sub_self]
  have hX : x=v+(inner ℝ z x:ℝ)•z := by dsimp [v]; abel
  have hNorm : ‖v‖^2 ≤ ‖x‖^2 := by
    conv_rhs => rw [hX]
    rw [← real_inner_self_eq_norm_sq (v+_)]
    have hVr : (inner ℝ v z:ℝ)=0 := by rwa [real_inner_comm]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hV,hVr,
      real_inner_self_eq_norm_sq v,hZz,mul_zero,add_zero,zero_add,mul_one]
    nlinarith only [sq_nonneg (inner ℝ z x:ℝ)]
  have hBz : B z=0 := by
    change A z - ell • averageProjection z z = 0
    rw [averageProjection_apply,hZz,one_smul,hEig,sub_self]
  have hBv : B v=A v := by
    change A v - ell • averageProjection z v = A v
    rw [averageProjection_apply,hV,zero_smul,smul_zero,sub_zero]
  have hI : (inner ℝ z (A v):ℝ)=0 := by rw [hSym,hEig,real_inner_smul_left,hV,mul_zero]
  have hQ : (inner ℝ x (B x):ℝ)=inner ℝ v (A v) := by
    conv_lhs => rw [hX]
    simp only [map_add,map_smul,hBz,hBv,smul_zero,add_zero,inner_add_left,
      real_inner_smul_left,hI,mul_zero]
  rw [hQ]
  exact (hOrth v hV).trans (mul_le_mul_of_nonneg_left hNorm hE)

end JSP960.BookPrivateCavity



namespace JSP960.BookPrivateCavity
open scoped BigOperators
variable {R : Type*} [Fintype R] [DecidableEq R]

theorem euc_nonnegative_row_power (A : EucOp R) (u : EuclideanSpace ℝ R) {H b : ℝ}
    (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hn : ∀ i j, 0 ≤ A (EuclideanSpace.single j 1) i)
    (hrow : ∀ i, ∑ j, A (EuclideanSpace.single j 1) i ≤ H)
    (hu : ∀ i, |u i| ≤ b) (k : ℕ) :
    ∀ i, |(A^k) u i| ≤ H^k*b := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    intro i
    rw [pow_succ' A,mul_apply_eq_comp,eucOperator_expand]
    calc
      _ ≤ ∑ j, |A (EuclideanSpace.single j 1) i * ((A^k) u) j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, A (EuclideanSpace.single j 1) i * (H^k*b) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (hn i j)]
        exact mul_le_mul_of_nonneg_left (ih j) (hn i j)
      _ ≤ _ := by
        rw [← Finset.sum_mul,pow_succ' H,mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrow i) (by positivity)

theorem euc_link_eigenmode_sup_from_rows (A : EucOp R) (hA : cavitySymmetric A)
    (u z : EuclideanSpace ℝ R) (hu : ‖u‖=1) (hz : ‖z‖=1)
    {H b eps ell : ℝ} (hH : 0 ≤ H) (hb : 0 ≤ b) (hell : 0 < ell)
    (hMode : A z=ell • z) (hB : ‖A-ell•averageProjection z‖ ≤ eps)
    (hC : (inner ℝ z u:ℝ) ≠ 0)
    (hn : ∀ i j, 0 ≤ A (EuclideanSpace.single j 1) i)
    (hrow : ∀ i, ∑ j, A (EuclideanSpace.single j 1) i ≤ H)
    (huSup : ∀ i, |u i| ≤ b) (k : ℕ) (i : R) :
    |z i| ≤ (H^(k+1)*b+eps^(k+1))/(ell^(k+1)*|(inner ℝ z u:ℝ)|) := by
  have hQ := euc_link_power_bilinear A hA z (EuclideanSpace.single i 1) u hz hMode hB k
  rw [real_inner_comm (EuclideanSpace.single i 1) z,PiLp.norm_single] at hQ
  simp only [EuclideanSpace.inner_single_left,map_one,one_mul,norm_one,
    hu,mul_one] at hQ
  have hI := (euc_nonnegative_row_power A u hH hb hn hrow huSup (k+1) i)
  have h : |ell^(k+1)*z i*(inner ℝ z u:ℝ)| ≤ H^(k+1)*b+eps^(k+1) := by
    calc
      _ = |((A^(k+1)) u i) - (((A^(k+1)) u i) - ell^(k+1)*z i*(inner ℝ z u:ℝ))| := by congr 1; ring
      _ ≤ _ := by
        have ht := abs_add_le ((A^(k+1)) u i) (-(((A^(k+1)) u i) - ell^(k+1)*z i*(inner ℝ z u:ℝ)))
        rw [abs_neg, ← sub_eq_add_neg] at ht
        exact ht.trans (add_le_add hI hQ)
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hell _)] at h
  apply (le_div_iff₀ (mul_pos (pow_pos hell _) (abs_pos.mpr hC))).mpr
  convert h using 1; ring

end JSP960.BookPrivateCavity

namespace JSP960.BookPrivateCavity
variable {R : Type*} [Fintype R]

/-- A true leading mode, with the full residual spectral norm of the
perturbation, not a separate postulate about an ideal regular link. -/
theorem exact_mode_of_close_rank_one (A : EucOp R) (hA : cavitySymmetric A)
    (u : EuclideanSpace ℝ R) (hu : ‖u‖=1) {eps : ℝ} (hE : 0 ≤ eps) (hEs : eps < 1/2)
    (hC : ‖A-averageProjection u‖≤eps) :
    ∃ z : EuclideanSpace ℝ R, ∃ ell : ℝ, ‖z‖=1 ∧ A z=ell • z ∧
      1-eps ≤ ell ∧ ell ≤ 1+eps ∧
      1-2*eps ≤ (inner ℝ u z:ℝ)^2 ∧ ‖A-ell•averageProjection z‖≤eps := by
  obtain ⟨z,ell,hz,hEig,hMax⟩ := symmetric_unit_rayleigh_top A hA u hu
  obtain ⟨hL,hD,hB⟩ := rank_one_exact_gap A hA u z hu hz hE hEs hC hEig hMax
  have hI : |(inner ℝ u z:ℝ)| ≤ 1 := by
    have h : ‖(inner ℝ u z:ℝ)‖ ≤ ‖u‖*‖z‖ := norm_inner_le_norm u z
    simpa only [Real.norm_eq_abs,hu,hz,mul_one] using h
  have hQ := (abs_le.mp (rank_one_rayleigh_corridor A u hC z)).2
  rw [hEig,real_inner_smul_right,real_inner_self_eq_norm_sq,hz,one_pow,mul_one] at hQ
  have hh := pow_le_pow_left₀ (abs_nonneg (inner ℝ u z:ℝ)) hI 2
  rw [sq_abs,one_pow] at hh
  exact ⟨z,ell,hz,hEig,hL,by linarith only [hQ,hh],hD,hB⟩

end JSP960.BookPrivateCavity

