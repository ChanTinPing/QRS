module

public import Response.SATSign.FaceWeightedRows
@[expose] public section

namespace Response.SATSign
open Finset

def intCoeffStep (D p q v : ℤ) (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => p*x 0/D
  | j+1 => (p*x (j+1)+q*x j+v*intCoeffStep D p q v x j)/D

noncomputable def realCoeffStep (p q v : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => p*x 0
  | j+1 => p*x (j+1)+q*x j+v*realCoeffStep p q v x j

noncomputable def scaledRow (D : ℤ) (x : ℕ → ℤ) (j : ℕ) : ℝ := (x j:ℝ)/D

theorem scaledFloor_error {D : ℤ} (hD : 0<D) (a : ℤ) :
    |((a/D:ℤ):ℝ)/(D:ℝ)-(a:ℝ)/(D:ℝ)^2|≤1/(D:ℝ) := by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have h1 := floor_le_div a hD
  have h2 := div_sub_one_lt_floor a hD
  rw [show ((a/D:ℤ):ℝ)/(D:ℝ)-(a:ℝ)/(D:ℝ)^2 =
        (((a/D:ℤ):ℝ)-(a:ℝ)/(D:ℝ))/(D:ℝ) by field_simp [hDr.ne']]
  rw [abs_div,abs_of_pos hDr]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith,by linarith⟩) hDr.le

noncomputable def intCoeffDefect (D p q v : ℤ) (x : ℕ → ℤ) (j : ℕ) : ℝ :=
  let y := scaledRow D (intCoeffStep D p q v x)
  y j-((p:ℝ)/D*scaledRow D x j+(q:ℝ)/D*prevRow (scaledRow D x) j+
      (v:ℝ)/D*prevRow y j)

theorem intCoeffDefect_bound {D : ℤ} (hD : 0<D) (p q v : ℤ) (x : ℕ → ℤ) (j : ℕ) :
    |intCoeffDefect D p q v x j|≤1/(D:ℝ) := by
  have hr : (D:ℝ)≠0 := by positivity
  cases j with
  | zero =>
    unfold intCoeffDefect scaledRow
    simp only [prevRow,mul_zero,add_zero,intCoeffStep]
    have h : (p:ℝ)/D*((x 0:ℝ)/D) = ((p*x 0:ℤ):ℝ)/(D:ℝ)^2 := by push_cast; field_simp
    rw [h]
    exact scaledFloor_error hD (p*x 0)
  | succ j =>
    let R := p*x (j+1)+q*x j+v*intCoeffStep D p q v x j
    have h : (p:ℝ)/D*((x (j+1):ℝ)/D)+(q:ℝ)/D*((x j:ℝ)/D)+
        (v:ℝ)/D*((intCoeffStep D p q v x j:ℝ)/D)=(R:ℝ)/(D:ℝ)^2 := by
      unfold R
      push_cast
      field_simp
    unfold intCoeffDefect scaledRow
    change |((R/D:ℤ):ℝ)/(D:ℝ)-
      ((p:ℝ)/D*((x (j+1):ℝ)/D)+(q:ℝ)/D*((x j:ℝ)/D)+
        (v:ℝ)/D*((intCoeffStep D p q v x j:ℝ)/D))|≤_
    rw [h]
    exact scaledFloor_error hD R

def intCoeffLayers (D p q v : ℤ) (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => x
  | k+1 => intCoeffStep D p q v (intCoeffLayers D p q v x k)

noncomputable def realCoeffLayers (p q v : ℝ) (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => x
  | k+1 => realCoeffStep p q v (realCoeffLayers p q v x k)

/-- Directly applicable to the signed Python recurrence. The floor is paid
on the same integer expression reused in the next column. -/
theorem coeffLayers_cast_error {D : ℤ} (hD : 0<D) (p' q' v' : ℤ) (z : ℕ → ℤ)
    {p q v : ℝ} (x : ℕ → ℝ) (N : ℕ)
    (hp : |p|≤1) (hq : |q|≤1) (hv : |v|≤1)
    (hp' : |(p':ℝ)/D|≤1) (hq' : |(q':ℝ)/D|≤1) (hv' : |(v':ℝ)/D|≤1)
    (hpδ : |(p':ℝ)/D-p|≤1/(D:ℝ)) (hqδ : |(q':ℝ)/D-q|≤1/(D:ℝ))
    (hvδ : |(v':ℝ)/D-v|≤1/(D:ℝ))
    (hx0 : rowMass N x≤2) (hz0 : rowMass N (scaledRow D z-x)≤16/(D:ℝ)) :
    ∀ i,rowMass N (realCoeffLayers p q v x i)≤2*3^i ∧
      rowMass N (scaledRow D (intCoeffLayers D p' q' v' z i)-realCoeffLayers p q v x i)
        ≤16*(i+1)*3^i/(D:ℝ) := by
  let X := realCoeffLayers p q v x
  let Y := intCoeffLayers D p' q' v' z
  let A := fun i=>scaledRow D (Y i)
  let E := fun i=>intCoeffDefect D p' q' v' (Y i)
  have h0 : rowMass N (A 0-X 0)≤16*(1/(D:ℝ)) := by
    change rowMass N (scaledRow D z-x)≤_
    simpa only [mul_one_div] using hz0
  have H := rowMass_weightedStability N X A E hp hq hv hp' hq' hv' (by positivity)
    hpδ hqδ hvδ hx0 h0 (fun i j _=>intCoeffDefect_bound hD _ _ _ _ _) 
    (fun i j _=>by cases j <;> simp [X,realCoeffLayers,realCoeffStep,prevRow])
    (fun i j _=>by
      unfold A Y E intCoeffDefect
      simp only [intCoeffLayers]
      ring)
  intro i
  refine ⟨(H i).1,?_⟩
  simpa only [mul_one_div] using (H i).2

def initialCoeffOuter (D v : ℤ) : ℕ → ℤ
  | 0 => D
  | j+1 => initialCoeffOuter D v j * v / D

def initialCoeffInner (D v : ℤ) (j : ℕ) : ℤ :=
  if j=0 then D else if j=1 then -v else 0

def realInitialCoeffInner (v : ℝ) (j : ℕ) : ℝ :=
  if j=0 then 1 else if j=1 then -v else 0

theorem initialCoeffInner_sound {D v' : ℤ} {v : ℝ} (hD : 0<D) (hv : |v|≤1)
    (hvδ : |(v':ℝ)/D-v|≤1/(D:ℝ)) (N : ℕ) :
    rowMass N (realInitialCoeffInner v)≤2 ∧
      rowMass N (scaledRow D (initialCoeffInner D v')-realInitialCoeffInner v)≤16/(D:ℝ) := by
  have hDr : 0<(D:ℝ) := by positivity
  constructor
  · exact (rowMass_of_pointwise _ _ (by norm_num : (0:ℝ)≤1) (by
      intro j _
      unfold realInitialCoeffInner
      split_ifs <;> simp [abs_neg,hv])).trans (by norm_num)
  · have h := rowMass_of_pointwise N (scaledRow D (initialCoeffInner D v')-realInitialCoeffInner v)
      (show 0≤1/(D:ℝ) by positivity) (by
        intro j _
        unfold scaledRow realInitialCoeffInner initialCoeffInner
        simp only [Pi.sub_apply]
        split_ifs
        · simp [hDr.ne',hDr.le]
        · rw [Int.cast_neg,neg_div,show -((v':ℝ)/D)- -v = -((v':ℝ)/D-v) by ring,abs_neg]
          exact hvδ
        · simp [hDr.le])
    exact h.trans (by rw [mul_one_div]; gcongr; norm_num)

theorem initialCoeffOuter_sound {D v' : ℤ} {v : ℝ} (hD : 0<D) (hv : |v|≤1)
    (hv' : |(v':ℝ)/D|≤1) (hvδ : |(v':ℝ)/D-v|≤1/(D:ℝ)) (N : ℕ) :
    rowMass N (fun j=>v^j)≤2 ∧
      rowMass N (scaledRow D (initialCoeffOuter D v')-(fun j=>v^j))≤16/(D:ℝ) := by
  have hDr : 0<(D:ℝ) := by positivity
  let x := fun j=>v^j
  let a := scaledRow D (initialCoeffOuter D v')
  let z := a-x
  let d := ((v':ℝ)/D)
  let e := fun j=>a j-d*prevRow a j-(if j=0 then 1 else 0)
  have hx : rowMass N x≤2 := by
    have h := rowMass_of_pointwise N x (by norm_num : (0:ℝ)≤1)
      (fun j _=>by unfold x; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv)
    simpa using h
  have he (j : ℕ) : |e j|≤1/(D:ℝ) := by
    cases j with
    | zero => simp [e,a,scaledRow,initialCoeffOuter,prevRow,hDr.ne',hDr.le]
    | succ j =>
      let R := initialCoeffOuter D v' j *v'
      have h : d*a j=(R:ℝ)/(D:ℝ)^2 := by
        unfold d a scaledRow R
        push_cast
        field_simp
      unfold e
      simp only [prevRow,Nat.succ_ne_zero,ite_false,sub_zero]
      rw [h]
      exact scaledFloor_error hD R
  let f := (fun j=>(d-v)*prevRow x j)+e
  have hz := rowMass_solve N (0 : ℕ → ℝ) z f (p:=0) (q:=0) (v:=d) (by norm_num) (by norm_num) hv'
    (fun j _=>by
      cases j with
      | zero => simp [z,x,a,d,f,e,prevRow,scaledRow,initialCoeffOuter,hDr.ne']
      | succ j =>
        simp only [z,x, f,e, Pi.sub_apply, Pi.add_apply,prevRow,zero_mul,add_zero,
          Nat.succ_ne_zero,ite_false,sub_zero,pow_succ]
        ring)
  have hf := (rowMass_add N (fun j=>(d-v)*prevRow x j) e)
  rw [rowMass_smul] at hf
  have hδ : 0≤1/(D:ℝ) := by positivity
  have hprev : rowMass N (prevRow x)≤1 := by linarith only [hx,rowMass_prev N x]
  have hw := mul_le_mul hvδ hprev (rowMass_nonneg N _) hδ
  have hE := rowMass_of_pointwise N e hδ (fun j _=>he j)
  have hzero : rowMass N 0=0 := by simp [rowMass]
  rw [hzero,mul_zero,zero_add] at hz
  refine ⟨hx,?_⟩
  change rowMass N z≤_
  dsimp only [f] at hz
  change |d-v| * rowMass N (prevRow x)≤1/(D:ℝ)*1 at hw
  rw [show (16:ℝ)/D=16*(1/(D:ℝ)) by ring]
  linarith only [hz,hf,hw,hE,hδ]

set_option maxRecDepth 4096 in
/-- Numerical envelope for the two initial rows used in the optional
384-bit replay, with no Parseval or complex analytic hypotheses. -/
theorem wideCoeffEntry_error (p' q' v' : ℤ) (inner : Bool)
    {p q v : ℝ} (N i j : ℕ) (hi : i≤98) (hj : j≤98) (hN : j<N)
    (hp : |p|≤1) (hq : |q|≤1) (hv : |v|≤1)
    (hp' : |(p':ℝ)/(2:ℝ)^384|≤1) (hq' : |(q':ℝ)/(2:ℝ)^384|≤1)
    (hv' : |(v':ℝ)/(2:ℝ)^384|≤1)
    (hpδ : |(p':ℝ)/(2:ℝ)^384-p|≤1/(2:ℝ)^384)
    (hqδ : |(q':ℝ)/(2:ℝ)^384-q|≤1/(2:ℝ)^384)
    (hvδ : |(v':ℝ)/(2:ℝ)^384-v|≤1/(2:ℝ)^384) :
    let D := (2:ℤ)^384
    let x := if inner then realInitialCoeffInner v else fun j=>v^j
    let z := if inner then initialCoeffInner D v' else initialCoeffOuter D v'
    |scaledRow D (intCoeffLayers D p' q' v' z i) j-realCoeffLayers p q v x i j|≤1/(2:ℝ)^118 := by
  let D := (2:ℤ)^384
  have hD : 0<D := by unfold D; positivity
  have hcast : (D:ℝ)=(2:ℝ)^384 := by
    simpa only [Int.cast_ofNat] using (Int.cast_pow (R:=ℝ) 2 384)
  rw [← hcast] at hp' hq' hv' hpδ hqδ hvδ
  have H (x : ℕ→ℝ) (z : ℕ→ℤ)
      (h : rowMass N x≤2 ∧ rowMass N (scaledRow D z-x)≤16/(D:ℝ)) :
      |scaledRow D (intCoeffLayers D p' q' v' z i) j-realCoeffLayers p q v x i j|≤1/(2:ℝ)^118 := by
    have hh := (coeffLayers_cast_error hD p' q' v' z x N hp hq hv hp' hq' hv' hpδ hqδ hvδ h.1 h.2 i).2
    rw [hcast] at hh
    exact rowMass_384bit _ hi hj hN hh
  dsimp only
  split_ifs
  · exact H _ _ (initialCoeffInner_sound hD hv hvδ N)
  · exact H _ _ (initialCoeffOuter_sound hD hv hv' hvδ N)

end Response.SATSign

