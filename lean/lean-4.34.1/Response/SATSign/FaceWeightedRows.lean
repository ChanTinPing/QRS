module

public import Response.SATSign.FaceScoreTotal
@[expose] public section

namespace Response.SATSign
open Finset

def prevRow (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => x j

noncomputable def rowWeight (j : ℕ) : ℝ := (1/2:ℝ)^j

noncomputable def rowMass (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j∈range N,rowWeight j*|x j|

theorem rowMass_nonneg (N : ℕ) (x : ℕ → ℝ) : 0≤rowMass N x :=
  sum_nonneg fun j _=>mul_nonneg (by unfold rowWeight; positivity) (abs_nonneg _)

theorem rowMass_prev (N : ℕ) (x : ℕ → ℝ) :
    rowMass N (prevRow x) ≤ rowMass N x/2 := by
  cases N with
  | zero => simp [rowMass]
  | succ n =>
    unfold rowMass
    rw [sum_range_succ' (f:=fun j=>rowWeight j*|prevRow x j|)]
    simp only [prevRow,abs_zero,mul_zero,add_zero]
    have h (j : ℕ) : rowWeight (j+1)*|x j|=(rowWeight j*|x j|)/2 := by
      unfold rowWeight
      rw [pow_succ]
      ring
    simp_rw [h]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_range_succ (f:=fun j=>rowWeight j*|x j|)]
    have hz := mul_nonneg (by unfold rowWeight; positivity : 0≤rowWeight n) (abs_nonneg (x n))
    linarith

theorem rowWeight_sum (N : ℕ) : ∑ j∈range N,rowWeight j≤2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    change (∑ j∈range N,(1/2:ℝ)^(j+1))+(1/2:ℝ)^0≤2
    simp only [pow_succ,← sum_mul,pow_zero]
    change (∑ j∈range N,(1/2:ℝ)^j)≤2 at ih
    linarith only [ih]

theorem rowMass_add (N : ℕ) (x y : ℕ → ℝ) :
    rowMass N (x+y)≤rowMass N x+rowMass N y := by
  unfold rowMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by unfold rowWeight; positivity)

theorem rowMass_smul (N : ℕ) (a : ℝ) (x : ℕ → ℝ) :
    rowMass N (fun j=>a*x j)=|a| * rowMass N x := by
  unfold rowMass
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [abs_mul]
  ring

theorem rowMass_eq_on (N : ℕ) {x y : ℕ → ℝ} (h : ∀ j<N,x j=y j) :
    rowMass N x=rowMass N y := by
  unfold rowMass
  exact sum_congr rfl fun j hj=>by rw [h j (mem_range.mp hj)]

theorem rowMass_of_pointwise (N : ℕ) (x : ℕ → ℝ) {δ : ℝ}
    (hδ : 0≤δ) (h : ∀ j<N,|x j|≤δ) : rowMass N x≤2*δ := by
  unfold rowMass
  apply (sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (h j (mem_range.mp hj))
    (by unfold rowWeight; positivity))).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (rowWeight_sum N) hδ

/-- Finite geometric triangular solve. The proof uses only the weighted
absolute row sum, so both of the signed rational substitutions obey it. -/
theorem rowMass_solve (N : ℕ) (x y e : ℕ → ℝ) {p q v : ℝ}
    (hp : |p|≤1) (hq : |q|≤1) (hv : |v|≤1)
    (h : ∀ j<N,y j=p*x j+q*prevRow x j+v*prevRow y j+e j) :
    rowMass N y≤3*rowMass N x+2*rowMass N e := by
  let f := (fun j=>p*x j)+(fun j=>q*prevRow x j)+(fun j=>v*prevRow y j)+e
  have hh : rowMass N y=rowMass N f :=
    rowMass_eq_on N fun j hj=>by simpa [f] using h j hj
  have ha := rowMass_add N ((fun j=>p*x j)+(fun j=>q*prevRow x j)+(fun j=>v*prevRow y j)) e
  have hb := rowMass_add N ((fun j=>p*x j)+(fun j=>q*prevRow x j)) (fun j=>v*prevRow y j)
  have hc := rowMass_add N (fun j=>p*x j) (fun j=>q*prevRow x j)
  rw [rowMass_smul,rowMass_smul] at hc
  rw [rowMass_smul] at hb
  have hz (a : ℝ) (t : ℕ → ℝ) (ha : |a|≤1) : |a| * rowMass N t≤rowMass N t := by
    exact mul_le_of_le_one_left (rowMass_nonneg N t) ha
  dsimp only [f] at hh
  linarith only [hh,ha,hb,hc,hz p x hp,hz q (prevRow x) hq,hz v (prevRow y) hv,
    rowMass_prev N x,rowMass_prev N y]

theorem rowMass_coeff (N j : ℕ) (x : ℕ → ℝ) (hj : j<N) :
    |x j| ≤ (2:ℝ)^j*rowMass N x := by
  have h := single_le_sum (f:=fun k=>rowWeight k*|x k|)
    (fun k _=>mul_nonneg (by unfold rowWeight; positivity) (abs_nonneg _)) (mem_range.mpr hj)
  have hpos : 0<(2:ℝ)^j := by positivity
  unfold rowWeight at h
  have he : ((2:ℝ)^j)*((1/2:ℝ)^j)*|x j|=|x j| := by
    rw [← mul_pow]
    norm_num
  rw [← he]
  simpa only [rowMass,rowWeight,mul_assoc] using mul_le_mul_of_nonneg_left h hpos.le

theorem prevRow_sub (x y : ℕ → ℝ) : prevRow (x-y)=prevRow x-prevRow y := by
  funext j
  cases j <;> simp [prevRow]

theorem rowMass_weightedStability (N : ℕ) (x a : ℕ → ℕ → ℝ)
    (e : ℕ → ℕ → ℝ) {p q v p' q' v' δ : ℝ}
    (hp : |p|≤1) (hq : |q|≤1) (hv : |v|≤1)
    (hp' : |p'|≤1) (hq' : |q'|≤1) (hv' : |v'|≤1)
    (hδ : 0≤δ) (hpδ : |p'-p|≤δ) (hqδ : |q'-q|≤δ) (hvδ : |v'-v|≤δ)
    (hx0 : rowMass N (x 0)≤2) (ha0 : rowMass N (a 0-x 0)≤16*δ)
    (hE : ∀ i j, j<N → |e i j|≤δ)
    (hx : ∀ i j, j<N → x (i+1) j=p*x i j+q*prevRow (x i) j+v*prevRow (x (i+1)) j)
    (ha : ∀ i j, j<N → a (i+1) j=p'*a i j+q'*prevRow (a i) j+v'*prevRow (a (i+1)) j+e i j) :
    ∀ i,rowMass N (x i)≤2*3^i ∧ rowMass N (a i-x i)≤16*(i+1)*3^i*δ := by
  intro i
  induction i with
  | zero => simpa using ⟨hx0,ha0⟩
  | succ i ih =>
    let x0 := x i
    let x1 := x (i+1)
    let dz0 := a i-x i
    let dz1 := a (i+1)-x (i+1)
    have hh := rowMass_solve N x0 x1 0 hp hq hv
      (fun j hj=>by simpa [x0,x1] using hx i j hj)
    have hzero : rowMass N 0=0 := by simp [rowMass]
    rw [hzero,mul_zero,add_zero] at hh
    have b0 : rowMass N x0≤2*3^i := ih.1
    have b1 : rowMass N x1≤2*3^(i+1) := by rw [pow_succ]; linarith only [hh,b0]
    have b01 : rowMass N (prevRow x0)≤3^i := by linarith only [rowMass_prev N x0,b0]
    have b11 : rowMass N (prevRow x1)≤3^(i+1) := by linarith only [rowMass_prev N x1,b1]
    let y1 := fun j=>(p'-p)*x0 j
    let y2 := fun j=>(q'-q)*prevRow x0 j
    let y3 := fun j=>(v'-v)*prevRow x1 j
    let y := y1+y2+y3+e i
    have herr := rowMass_solve N dz0 dz1 y hp' hq' hv'
      (fun j hj=>by
        simp only [dz0,dz1,Pi.sub_apply,prevRow_sub,x0,x1,y,y1,y2,y3,Pi.add_apply]
        rw [hx i j hj,ha i j hj]
        ring)
    have hY1 : rowMass N y1≤δ*(2*3^i) := by
      unfold y1
      rw [rowMass_smul]
      exact mul_le_mul hpδ b0 (rowMass_nonneg _ _) hδ
    have hY2 : rowMass N y2≤δ*3^i := by
      unfold y2
      rw [rowMass_smul]
      exact mul_le_mul hqδ b01 (rowMass_nonneg _ _) hδ
    have hY3 : rowMass N y3≤δ*3^(i+1) := by
      unfold y3
      rw [rowMass_smul]
      exact mul_le_mul hvδ b11 (rowMass_nonneg _ _) hδ
    have hY4 := rowMass_of_pointwise N (e i) hδ (hE i)
    have hY : rowMass N y≤8*δ*3^i := by
      have h := (rowMass_add N (y1+y2+y3) (e i)).trans
        (add_le_add ((rowMass_add N (y1+y2) y3).trans (add_le_add (rowMass_add N y1 y2) le_rfl)) le_rfl)
      have h1 : 1≤(3:ℝ)^i := one_le_pow₀ (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 hδ
      change rowMass N y≤_
      rw [pow_succ] at hY3
      nlinarith only [h,hY1,hY2,hY3,hY4,h2]
    have bdz : rowMass N dz0≤16*(i+1)*3^i*δ := ih.2
    refine ⟨b1,?_⟩
    change rowMass N dz1≤_
    push_cast
    rw [pow_succ]
    nlinarith only [herr,hY,bdz,show 0≤δ*3^i by positivity]

theorem rowMass_384bit {N : ℕ} (x : ℕ → ℝ) {i j : ℕ}
    (hi : i≤98) (hj : j≤98) (hN : j<N)
    (h : rowMass N x≤16*(i+1)*3^i/(2:ℝ)^384) :
    |x j|≤1/(2:ℝ)^118 := by
  have H := (rowMass_coeff N j x hN).trans (mul_le_mul_of_nonneg_left h (by positivity : 0≤(2:ℝ)^j))
  have i' : (i:ℝ)+1≤99 := by exact_mod_cast (show i+1≤99 by omega)
  have hj' := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
  have hi' := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) hi
  have hu : (2:ℝ)^j*(16*((i:ℝ)+1)*3^i/2^384)≤2^98*(16*99*3^98/2^384) := by
    gcongr
  exact H.trans (hu.trans (by
    rw [show (2:ℝ)^384=((2:ℝ)^96)^4 by rw [← pow_mul]]
    norm_num))

end Response.SATSign

