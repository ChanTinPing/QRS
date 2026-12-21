module

public import CriticalQueryTrueResidualForestSpectralCompression
public import CriticalQueryTrueResidualForestNativePerronReady
public import CriticalQueryTrueResidualForestNativePerronContraction
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_hole_subtype_centered_norm (H R : Finset V)
    (A : V→V→ℝ) (q d L : ℝ) (hHR : H⊆R) (hd : 0<d)
    (hH : 0<(H.card:ℝ))
    (hMean : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*d)
    (hOp : ∀ f : V→ℝ, (∑ x∈R,(forestKernelApply R (fun x y=>A x y-q) f x)^2)≤
      L^2*(∑ x∈R,(f x)^2)) (f : H→ℝ) :
    forestSq univ (forestKernelApply univ
      (fun (x y : H)=>A x y-d/(Fintype.card H:ℝ)) f) ≤
      (2*L)^2*forestSq univ f := by
  let g := fun x : V => if h : x∈H then f ⟨x,h⟩ else 0
  have hg (x : H) : g x=f x := by simp [g]
  have hp := forest_signed_compressed_recenter H A q d L hd hH hMean
    (forest_signed_kernel_compression H R hHR (fun x y=>A x y-q) L hOp) g
  rw [←sum_coe_sort H, ←sum_coe_sort H] at hp
  simp_rw [hg] at hp
  have he (x : H) :
      forestKernelApply univ (fun (x y : H)=>A x y-d/(Fintype.card H:ℝ)) f x =
        d*forestKernelApply H (fun x y=>A x y/d-1/(H.card:ℝ)) g x := by
    unfold forestKernelApply
    rw [←sum_coe_sort H,mul_sum,Fintype.card_coe]
    apply sum_congr rfl
    intro y hy
    rw [hg]
    field_simp [hd.ne',hH.ne']
    ring
  unfold forestSq
  simp_rw [he,mul_pow,←mul_sum]
  have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg d)
  have hc : d^2*((2*L/d)^2)= (2*L)^2 := by
    field_simp [hd.ne']
  rw [←mul_assoc,hc] at hm
  simpa only [mul_pow] using hm

theorem forest_hole_positive_perron (H R : Finset V)
    (A : V→V→ℝ) (q d L ρ w : ℝ) (j : ℕ) (hHR : H⊆R)
    (hd : 0<d) (hH : 0<(H.card:ℝ))
    (hL : 0≤L) (hLd : 2*L≤d/2)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (hw : 0≤w)
    (hA : ∀ x y,0≤A x y) (hA1 : ∀ x y,A x y≤1) (hSym : ∀ x y,A x y=A y x)
    (hMean : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*d)
    (hRows : ∀ x∈H,(1-ρ)*d≤forestHostDegree H A x ∧ forestHostDegree H A x≤(1+ρ)*d)
    (hOp : ∀ f : V→ℝ, (∑ x∈R,(forestKernelApply R (fun x y=>A x y-q) f x)^2)≤
      L^2*(∑ x∈R,(f x)^2))
    (hW : ∑ x∈H,(forestHostDegree H A x-d)^2≤(H.card:ℝ)*d^2*w)
    (hK : (6*(2*L/d)^2)^j*(H.card:ℝ)≤1/16)
    (hLo : 3/4≤((1-ρ)/(1+2*w))^j) (hHi : (1+ρ)^j≤7/4) :
    let B := fun (x y : H)=>A x y
    ∃ lam : ℝ, ∃ ψ : H→ℝ, d≤lam ∧ lam≤d*(1+2*w) ∧
      (∀ x,1/2≤ψ x ∧ ψ x≤2) ∧
      (∀ x,(∑ y,B x y*ψ y)=lam*ψ x) ∧
      (∀ x y,forestPerronTransition B lam ψ x y≤4/lam) ∧
      (∀ f : H→ℝ,(∑ x,forestPerronMass ψ x*
        (forestKernelApply univ (fun a b=>forestPerronTransition B lam ψ a b-forestPerronMass ψ b) f x)^2)≤
        (34*(2*L/lam)^2)*(∑ x,forestPerronMass ψ x*(f x)^2)) := by
  dsimp only
  let B := fun (x y : H)=>A x y
  haveI : Nonempty H := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hH)
    exact ⟨⟨x,hx⟩⟩
  have hC : Fintype.card H=H.card := Fintype.card_coe _
  have hRow (x : H) : forestHostDegree univ B x=forestHostDegree H A x := by
    unfold forestHostDegree B
    exact sum_coe_sort H _
  have hM' : ∑ x,forestHostDegree univ B x=(Fintype.card H:ℝ)*d := by
    rw [hC]
    simp_rw [hRow]
    rw [sum_coe_sort H]
    exact hMean
  have hW' : ∑ x,(forestHostDegree univ B x-d)^2≤(Fintype.card H:ℝ)*d^2*w := by
    rw [hC]
    simp_rw [hRow]
    exact (sum_coe_sort H (fun x=>(forestHostDegree H A x-d)^2)).le.trans hW
  have hn := forest_hole_subtype_centered_norm H R A q d L hHR hd hH hMean hOp
  obtain ⟨lam,φ,hl,hu,hφ,hEq⟩ := forest_native_positive_flat_mode B d (2*L) ρ w j
    hd (by positivity) hLd hρ hρ1 hw (fun _ _=>hA _ _) (fun _ _=>hSym _ _) hM'
    (fun x=>by rw [hRow]; exact hRows x x.property) hn hW' (by simpa only [hC] using hK) hLo hHi
  have hm : 0<lam := hd.trans_le hl
  have hEv (x : H) : (∑ y,B x y*φ y)=lam*φ x := congrFun hEq x
  refine ⟨lam,φ,hl,hu,hφ,hEv,?_,?_⟩
  · intro x y
    have hx : 0<φ x := by linarith [(hφ x).1]
    unfold forestPerronTransition
    apply (div_le_iff₀ (mul_pos hm hx)).mpr
    rw [div_mul_eq_mul_div]
    have he : 4*(lam*φ x)/lam=4*φ x := by field_simp; ring
    rw [he]
    calc
      _ ≤ 1*φ y := mul_le_mul_of_nonneg_right (hA1 x y) (by linarith [(hφ y).1])
      _ ≤ _ := by linarith [(hφ x).1,(hφ y).2]
  · exact forest_perron_centered_contraction B φ lam _ (2*L) hm
      (fun _ _=>hSym _ _) hφ hEv hn

#print axioms forest_hole_positive_perron

#print axioms forest_hole_subtype_centered_norm
end
end JSP960.CriticalQuery.FixedSample
