module

public import CriticalQueryTrueResidualForestNativePerronCycle
public import CriticalQueryTrueResidualForestSixthWalk
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq V] in
theorem forest_perron_orthogonal_bound (A : V→V→ℝ) (φ : V→ℝ)
    (lam p L : ℝ) (hSym : ∀ x y,A x y=A y x)
    (hφ : ∀ x,1/2≤φ x ∧ φ x≤2)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hOp : ∀ f : V→ℝ,forestSq univ
      (forestKernelApply univ (fun x y=>A x y-p) f)≤L^2*forestSq univ f)
    (f : V→ℝ) (hf : ∑ x,φ x*f x=0) :
    forestSq univ (forestKernelApply univ A f)≤34*L^2*forestSq univ f := by
  let U : Finset V := univ
  let n : ℝ := Fintype.card V
  let E := forestKernelApply U (fun x y=>A x y-p) f
  let v := p*(∑ y,f y)
  let t := ∑ y,φ y
  let F := forestSq U f
  let S := forestSq U φ
  have hn : 0<n := Nat.cast_pos.mpr Fintype.card_pos
  have hF : 0≤F := sum_nonneg (fun _ _=>sq_nonneg _)
  have hS : 0≤S := sum_nonneg (fun _ _=>sq_nonneg _)
  have ht : n/2≤t := by
    have ht' := sum_le_sum (s:=(univ:Finset V)) (fun x _=>(hφ x).1)
    simpa only [sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,one_mul,n,t] using ht'
  have ht0 : 0<t := (half_pos hn).trans_le ht
  have hS' : S≤4*n := by
    have hh := sum_le_sum (s:=(univ:Finset V)) (fun x _=>
      pow_le_pow_left₀ (show 0≤φ x by linarith [(hφ x).1]) (hφ x).2 2)
    unfold S forestSq U
    simpa only [sum_const,card_univ,nsmul_eq_mul,n,show (2:ℝ)^2=4 by norm_num,mul_comm n 4] using hh
  have hE (x : V) : forestKernelApply U A f x=E x+v := by
    unfold E v forestKernelApply U
    simp only [sub_mul,sum_sub_distrib,←mul_sum]
    ring
  have hI : forestInner U φ (forestKernelApply U A f)=0 := by
    rw [←forest_inner_symmetric_kernel _ _ (fun x _ y _=>hSym x y)]
    have he (x : V) : forestKernelApply U A φ x=lam*φ x := hev x
    unfold forestInner
    simp only [he,mul_assoc,←mul_sum,U,hf,mul_zero]
  have hIE : forestInner U φ E=-(v*t) := by
    simp_rw [forestInner,hE,mul_add,sum_add_distrib,←sum_mul,U,←show t=∑ x,φ x from rfl] at hI
    change (∑ x,φ x*E x)=_
    linarith only [hI]
  have hfE : forestSq U E≤L^2*F := hOp f
  have hi := forest_inner_square U φ E
  rw [hIE,neg_sq] at hi
  have hVT : v^2*t^2≤4*n*(L^2*F) := by
    have h := mul_le_mul hS' hfE (sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity : 0≤4*n)
    nlinarith only [hi,h]
  have hV : n*v^2≤16*L^2*F := by
    have htSq := pow_le_pow_left₀ (half_pos hn).le ht 2
    have h0 := mul_le_mul_of_nonneg_left htSq (sq_nonneg v)
    have h1 : n*v^2*n≤(16*L^2*F)*n := by nlinarith only [h0,hVT]
    exact le_of_mul_le_mul_right h1 hn
  have hQE (x : V) : (E x+v)^2≤2*(E x)^2+2*v^2 := by nlinarith only [sq_nonneg (E x-v)]
  calc
    _ ≤ 2*forestSq U E+2*n*v^2 := by
      change (∑ x∈U,(forestKernelApply U A f x)^2)≤2*forestSq U E+2*n*v^2
      simp_rw [hE]
      unfold forestSq
      have h := sum_le_sum (s:=U) (fun x _=>hQE x)
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,U,card_univ] at h
      nlinarith only [h]
    _ ≤ _ := by nlinarith only [hfE,hV]

omit [DecidableEq V] [Nonempty V] in
theorem forest_perron_orthogonal_from_angle (A : V→V→ℝ) (φ : V→ℝ)
    (lam p L C : ℝ) (hSym : ∀ x y,A x y=A y x)
    (ht : 0<∑ x,φ x) (hAngle : (Fintype.card V:ℝ)*(∑ x,φ x^2)≤C*(∑ x,φ x)^2)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hOp : ∀ f : V→ℝ,forestSq univ
      (forestKernelApply univ (fun x y=>A x y-p) f)≤L^2*forestSq univ f)
    (f : V→ℝ) (hf : ∑ x,φ x*f x=0) :
    forestSq univ (forestKernelApply univ A f)≤(2*(1+C))*L^2*forestSq univ f := by
  let U : Finset V := univ
  let n : ℝ := Fintype.card V
  let E := forestKernelApply U (fun x y=>A x y-p) f
  let v := p*(∑ y,f y)
  let t := ∑ y,φ y
  let F := forestSq U f
  let S := forestSq U φ
  have hn : 0≤n := Nat.cast_nonneg _
  have hF : 0≤F := sum_nonneg (fun _ _=>sq_nonneg _)
  have hS : 0≤S := sum_nonneg (fun _ _=>sq_nonneg _)
  have ht0 : 0<t := ht
  have hE (x : V) : forestKernelApply U A f x=E x+v := by
    unfold E v forestKernelApply U
    simp only [sub_mul,sum_sub_distrib,←mul_sum]
    ring
  have hI : forestInner U φ (forestKernelApply U A f)=0 := by
    rw [←forest_inner_symmetric_kernel _ _ (fun x _ y _=>hSym x y)]
    have he (x : V) : forestKernelApply U A φ x=lam*φ x := hev x
    unfold forestInner
    simp only [he,mul_assoc,←mul_sum,U,hf,mul_zero]
  have hIE : forestInner U φ E=-(v*t) := by
    simp_rw [forestInner,hE,mul_add,sum_add_distrib,←sum_mul,U,←show t=∑ x,φ x from rfl] at hI
    change (∑ x,φ x*E x)=_
    linarith only [hI]
  have hfE : forestSq U E≤L^2*F := hOp f
  have hi := forest_inner_square U φ E
  rw [hIE,neg_sq] at hi
  have hV : n*v^2≤C*L^2*F := by
    have h1 := mul_le_mul_of_nonneg_left hi hn
    have h2 := mul_le_mul_of_nonneg_left hfE hS
    have h3 := mul_le_mul_of_nonneg_right hAngle (mul_nonneg (sq_nonneg L) hF)
    have h4 : (n*v^2)*t^2≤(C*L^2*F)*t^2 := by
      change n*(v*t)^2≤n*(S*forestSq U E) at h1
      change n*S*(L^2*F)≤C*t^2*(L^2*F) at h3
      nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hn,h3]
    exact le_of_mul_le_mul_right h4 (sq_pos_of_pos ht0)
  have hQE (x : V) : (E x+v)^2≤2*(E x)^2+2*v^2 := by nlinarith only [sq_nonneg (E x-v)]
  calc
    _ ≤ 2*forestSq U E+2*n*v^2 := by
      change (∑ x∈U,(forestKernelApply U A f x)^2)≤2*forestSq U E+2*n*v^2
      simp_rw [hE]
      unfold forestSq
      have h := sum_le_sum (s:=U) (fun x _=>hQE x)
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,U,card_univ] at h
      nlinarith only [h]
    _ ≤ _ := by nlinarith only [hfE,hV]

omit [DecidableEq V] in
theorem forest_perron_centered_contraction (A : V→V→ℝ) (φ : V→ℝ)
    (lam p L : ℝ) (hLam : 0<lam) (hSym : ∀ x y,A x y=A y x)
    (hφ : ∀ x,1/2≤φ x ∧ φ x≤2)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hOp : ∀ f : V→ℝ,forestSq univ
      (forestKernelApply univ (fun x y=>A x y-p) f)≤L^2*forestSq univ f)
    (f : V→ℝ) :
    let P := forestPerronTransition A lam φ
    let π := forestPerronMass φ
    (∑ x,π x*(forestKernelApply univ (fun x y=>P x y-π y) f x)^2)≤
      (34*(L/lam)^2)*(∑ x,π x*(f x)^2) := by
  dsimp only
  let S : ℝ := ∑ x,φ x^2
  let π := forestPerronMass φ
  let P := forestPerronTransition A lam φ
  let m := ∑ x,π x*f x
  let g := fun x=>φ x*(f x-m)
  let F := forestSq univ g
  have hp (x : V) : 0<φ x := by linarith [(hφ x).1]
  have hS : 0<S := by
    obtain ⟨x⟩ := ‹Nonempty V›
    exact sum_pos' (fun y _=>sq_nonneg _) ⟨x,mem_univ _,pow_pos (hp x) _⟩
  have hm : ∑ x,φ x^2*f x=S*m := by
    unfold m π forestPerronMass
    simp only [div_mul_eq_mul_div,←sum_div]
    field_simp [hS.ne']
    dsimp only [S]
    ring
  have hg : ∑ x,φ x*g x=0 := by
    unfold g
    simp only [←mul_assoc,←pow_two,mul_sub,sum_sub_distrib,←sum_mul,hm,S,sub_self]
  have hF : F≤∑ x,φ x^2*f x^2 := by
    unfold F forestSq
    have h (x : V) : (g x)^2=φ x^2*f x^2-2*m*(φ x^2*f x)+m^2*φ x^2 := by unfold g; ring
    simp_rw [h]
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,hm,←show S=∑ x,φ x^2 from rfl]
    have hm0 : 0≤S*m^2 := mul_nonneg hS.le (sq_nonneg _)
    nlinarith only [hm0]
  have hK (x : V) :
      forestKernelApply univ (fun x y=>P x y-π y) f x=
        forestKernelApply univ A g x/(lam*φ x) := by
    unfold forestKernelApply
    simp only [sub_mul,sum_sub_distrib,←show m=∑ x,π x*f x from rfl]
    unfold P forestPerronTransition
    simp only [div_mul_eq_mul_div,←sum_div]
    have hSum : (∑ y,A x y*g y)=(∑ y,A x y*φ y*f y)-m*(lam*φ x) := by
      simp only [g,mul_sub,mul_assoc,sum_sub_distrib,←mul_sum]
      have h := hev x
      rw [←h]
      simp only [←mul_assoc,←sum_mul]
      ring
    rw [hSum]
    field_simp [hLam.ne',(hp x).ne']
    ring
  have hMetric (x : V) :
      π x*(forestKernelApply univ (fun x y=>P x y-π y) f x)^2=
        (forestKernelApply univ A g x)^2/(lam^2*S) := by
    rw [hK]
    unfold π forestPerronMass
    field_simp [hLam.ne',(hp x).ne',hS.ne']
    dsimp only [S]
    ring
  have hInput : ∑ x,π x*f x^2 = (∑ x,φ x^2*f x^2)/S := by
    unfold π forestPerronMass
    simp only [div_mul_eq_mul_div,←sum_div]
    rfl
  change (∑ x,π x*(forestKernelApply univ (fun x y=>P x y-π y) f x)^2)≤_
  simp_rw [hMetric]
  rw [←sum_div,hInput]
  have h := forest_perron_orthogonal_bound A φ lam p L hSym hφ hev hOp g hg
  have h' := h.trans (mul_le_mul_of_nonneg_left hF (show 0≤34*L^2 by positivity))
  apply (div_le_iff₀ (mul_pos (pow_pos hLam _) hS)).mpr
  convert h' using 1
  field_simp [hLam.ne',hS.ne']

#print axioms forest_perron_centered_contraction
#print axioms forest_perron_orthogonal_from_angle
#print axioms forest_perron_orthogonal_bound
end
end JSP960.CriticalQuery.FixedSample

