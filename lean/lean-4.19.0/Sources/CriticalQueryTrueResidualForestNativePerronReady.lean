module

public import CriticalQueryTrueResidualForestNativePerronExist
public import CriticalQueryTrueResidualForestNativePerronContraction
public import CriticalQueryTrueResidualForestNativeFlatMode
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq V] in
theorem forest_top_mode_angle_from_norm (A : V→V→ℝ) (d L lam : ℝ) (φ : V→ℝ)
    (hd : 0<d) (hL : 0≤L) (hLd : L≤d/2) (hLam : d≤lam)
    (hev : forestKernelApply univ A φ=(fun x=>lam*φ x))
    (hA : forestSq univ φ=1)
    (hOp : ∀ f : V→ℝ,forestSq univ
      (forestKernelApply univ (fun x y=>A x y-d/(Fintype.card V:ℝ)) f)≤L^2*forestSq univ f) :
    (Fintype.card V:ℝ)≤2*(∑ x,φ x)^2 := by
  let E := forestKernelApply univ (fun x y=>A x y-d/(Fintype.card V:ℝ)) φ
  let n : ℝ := Fintype.card V
  let t : ℝ := ∑ x,φ x
  have hn : 0<n := Nat.cast_pos.mpr Fintype.card_pos
  have hbound : |forestInner univ φ E|≤L := by
    have h := forest_inner_square univ φ E
    have h' := hOp φ
    change forestSq univ E≤_ at h'
    rw [hA,one_mul] at h
    rw [hA,mul_one] at h'
    apply (sq_le_sq₀ (abs_nonneg _) hL).mp
    rw [sq_abs]
    exact h.trans h'
  have hAE (x : V) : E x=lam*φ x-(d/n)*t := by
    unfold E forestKernelApply
    simp only [sub_mul,sum_sub_distrib,←mul_sum]
    change forestKernelApply univ A φ x-(d/n)*t=_
    rw [hev]
  have hi : forestInner univ φ E=lam-(d/n)*t^2 := by
    unfold forestInner
    simp only [hAE,mul_sub,sum_sub_distrib,←sum_mul]
    have h1 : (∑ x,φ x*(lam*φ x))=lam := by
      simp_rw [show ∀ x,φ x*(lam*φ x)=lam*φ x^2 from fun _=>by ring,←mul_sum]
      change lam*forestSq univ φ=lam
      rw [hA,mul_one]
    rw [h1]
    change lam-t*((d/n)*t)=_
    ring
  have h : d/2 ≤ (d/n)*t^2 := by
    rw [hi] at hbound
    linarith only [(abs_le.mp hbound).2,hLd,hLam]
  have hh : (d/2)*n≤d*t^2 := by
    apply (le_div_iff₀ hn).mp
    calc
      _≤_ := h
      _=_ := by ring
  have h' := le_of_mul_le_mul_left (show d*(n/2)≤d*t^2 by linarith only [hh]) hd
  change n≤2*t^2
  linarith only [h']

theorem forest_native_positive_flat_mode
    (A : V→V→ℝ) (d L ρ w : ℝ) (j : ℕ)
    (hd : 0<d) (hL : 0≤L) (hLd : L≤d/2)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (hw : 0≤w)
    (hA : ∀ x y,0≤A x y) (hSym : ∀ x y,A x y=A y x)
    (hMean : ∑ x,forestHostDegree univ A x=(Fintype.card V:ℝ)*d)
    (hRows : ∀ x,(1-ρ)*d≤forestHostDegree univ A x ∧ forestHostDegree univ A x≤(1+ρ)*d)
    (hNorm : ∀ f : V→ℝ,forestSq univ
      (forestKernelApply univ (fun x y=>A x y-d/(Fintype.card V:ℝ)) f)≤L^2*forestSq univ f)
    (hW : ∑ x,(forestHostDegree univ A x-d)^2≤(Fintype.card V:ℝ)*d^2*w)
    (hK : (6*(L/d)^2)^j*(Fintype.card V:ℝ)≤1/16)
    (hLo : 3/4≤((1-ρ)/(1+2*w))^j) (hHi : (1+ρ)^j≤7/4) :
    ∃ lam : ℝ, ∃ ψ : V→ℝ, d≤lam ∧ lam≤d*(1+2*w) ∧
      (∀ x,1/2≤ψ x ∧ ψ x≤2) ∧ forestKernelApply univ A ψ=(fun x=>lam*ψ x) := by
  obtain ⟨lam,φ,hφ0,hev0,hMax⟩ := forest_max_rayleigh_exists A hSym
  have hn : 0<(Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : forestRayleighNumerator univ A φ=lam*forestSq univ φ := by
    unfold forestRayleighNumerator forestSq
    rw [hev0,mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)
  have hTop := forest_max_rayleigh_relative_variance (univ : Finset V) A d
    (d/(Fintype.card V:ℝ)) L lam hd (by simpa using hn) hL hLd hSym (by simpa using hMean)
    hNorm hMax ⟨φ,by rw [hφ0]; norm_num,he⟩
  have hLam : 0<lam := hd.trans_le hTop.1
  have hlam : lam≤d*(1+2*w) := by
    have hU : (∑ x,(forestHostDegree univ A x-d)^2)/((Fintype.card V:ℝ)*d^2)≤w :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hW])
    dsimp only at hTop
    rw [card_univ] at hTop
    exact hTop.2.trans (mul_le_mul_of_nonneg_left (by linarith only [hU]) hd.le)
  have hAngle := forest_top_mode_angle_from_norm A d L lam φ hd hL hLd hTop.1 hev0 hφ0 hNorm
  have hT : (∑ x,φ x)≠0 := by
    intro h
    rw [h] at hAngle
    linarith only [hAngle,hn]
  let c : ℝ := if 0<∑ x,φ x then 1 else -1
  let φ' := fun x=>c*φ x
  have hc : c^2=1 := by unfold c; split <;> norm_num
  have hT' : 0<∑ x,φ' x := by
    simp only [φ',←mul_sum]
    unfold c
    split
    · simpa only [one_mul]
    · rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt ‹¬0<∑ x,φ x›) hT)
  have hSq : forestSq univ φ'=1 := by
    unfold φ' forestSq
    simp only [mul_pow,←mul_sum,hc,one_mul]
    exact hφ0
  have hAngle' : (Fintype.card V:ℝ)*(∑ x,φ' x^2)≤2*(∑ x,φ' x)^2 := by
    change _*forestSq univ φ'≤_
    rw [hSq,mul_one]
    simp only [φ',←mul_sum,mul_pow,hc,one_mul]
    exact hAngle
  have hEv (x : V) : (∑ y,A x y*φ' y)=lam*φ' x := by
    simp only [φ',←mul_assoc]
    have he (y : V) : A x y*c*φ y=c*(A x y*φ y) := by ring
    simp only [he,←mul_sum]
    change c*forestKernelApply univ A φ x=_
    rw [hev0]
    ring
  let M := fun x y=>A x y/lam
  have hM (f : V→ℝ) (x : V) : forestKernelApply univ M f x=forestKernelApply univ A f x/lam := by
    unfold M forestKernelApply
    simp only [div_mul_eq_mul_div,←sum_div]
  have hEvM : forestKernelApply univ M φ'=φ' := by
    funext x
    rw [hM]
    change (∑ y,A x y*φ' y)/lam=_
    rw [hEv, mul_div_cancel_left₀ _ hLam.ne']
  have hC (f : V→ℝ) (hf : forestInner univ φ' f=0) :
      forestSq univ (forestKernelApply univ M f)≤(6*(L/d)^2)*forestSq univ f := by
    have h := forest_perron_orthogonal_from_angle A φ' lam (d/(Fintype.card V:ℝ)) L 2
      hSym hT' hAngle' hEv hNorm f hf
    have hOne : forestSq univ (forestKernelApply univ M f)=
        forestSq univ (forestKernelApply univ A f)/lam^2 := by
      unfold forestSq
      simp_rw [hM, div_pow,←sum_div]
    rw [hOne]
    have hD : d^2≤lam^2 := pow_le_pow_left₀ hd.le hTop.1 _
    have hL0 : 0≤6*L^2*forestSq univ f := mul_nonneg (by positivity)
      (sum_nonneg (fun _ _=>sq_nonneg _))
    have hx : forestSq univ (forestKernelApply univ A f)≤6*L^2*forestSq univ f := by norm_num at h ⊢; exact h
    refine (div_le_div_of_nonneg_right hx (sq_nonneg _)).trans ?_
    refine (div_le_div_of_nonneg_left hL0 (sq_pos_of_pos hd) hD).trans_eq ?_
    rw [div_pow]
    ring
  have hMR (x : V) : ((1-ρ)/(1+2*w))≤∑ y,M x y ∧ (∑ y,M x y)≤1+ρ := by
    simp only [M,←sum_div]
    change _≤forestHostDegree univ A x/lam ∧ _≤_
    have h1 : 0<1+2*w := by linarith
    constructor
    · have h₂ := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hρ1) hd.le) hLam hlam
      have h₃ := div_le_div_of_nonneg_right (hRows x).1 hLam.le
      have eq : ((1-ρ)*d)/(d*(1+2*w))=(1-ρ)/(1+2*w) := by field_simp; ring
      rw [eq] at h₂
      exact h₂.trans h₃
    · exact (div_le_iff₀ hLam).mpr
        ((hRows x).2.trans (mul_le_mul_of_nonneg_left hTop.1 (by positivity)))
  obtain ⟨ψ,hψ,heψ⟩:=forest_positive_mode_flat_by_iterates M φ'
    ((1-ρ)/(1+2*w)) (1+ρ) (6*(L/d)^2) (div_nonneg (sub_nonneg.mpr hρ1) (by positivity)) (by positivity) (by positivity)
    (fun x y=>div_nonneg (hA x y) hLam.le) (fun x y=>by simp [M,hSym x y])
    hMR hEvM hT' hC j hK hLo hHi
  refine ⟨lam,ψ,hTop.1,hlam,hψ,?_⟩
  funext x
  have h := congrFun heψ x
  rw [hM] at h
  have hx := (div_eq_iff hLam.ne').mp h
  linarith only [hx]

#print axioms forest_native_positive_flat_mode
end
end JSP960.CriticalQuery.FixedSample

