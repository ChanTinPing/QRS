module

public import Response.SATSign.FaceWideArm
@[expose] public section

namespace Response.SATSign
open Finset

noncomputable def rowSum (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ j∈range N,x j

theorem rowSum_prev {N : ℕ} {x : ℕ → ℝ} (hx : ∀ j<N,0≤x j) :
    rowSum N (prevRow x)≤rowSum N x := by
  cases N with
  | zero => simp [rowSum]
  | succ n =>
    unfold rowSum
    rw [sum_range_succ' (f:=prevRow x),sum_range_succ (f:=x)]
    simp only [prevRow,add_zero]
    exact le_add_of_nonneg_right (hx n (by omega))

theorem rowSum_geom_bound (N : ℕ) {v : ℝ} (hv : 0≤v) (hv' : v<1) :
    rowSum N (fun j=>v^j)≤1/(1-v) := by
  induction N with
  | zero => simp [rowSum,sub_nonneg.mpr hv'.le]
  | succ n ih =>
    unfold rowSum at *
    rw [sum_range_succ']
    simp only [pow_succ,pow_zero,← sum_mul]
    have h := mul_le_mul_of_nonneg_right ih hv
    have h' : 1+(1/(1-v))*v=1/(1-v) := by
      field_simp [ne_of_gt (sub_pos.mpr hv')]
      ring
    linarith only [h,h']

theorem realCoeffStep_nonneg (x : ℕ → ℝ) {N : ℕ} {p q v : ℝ}
    (hp : 0≤p) (hq : 0≤q) (hv : 0≤v) (hx : ∀ j<N,0≤x j) :
    ∀ j<N,0≤realCoeffStep p q v x j := by
  intro j
  induction j with
  | zero => intro h; exact mul_nonneg hp (hx 0 h)
  | succ j ih =>
    intro h
    change 0≤p*x (j+1)+q*x j+v*realCoeffStep p q v x j
    exact add_nonneg (add_nonneg (mul_nonneg hp (hx _ h)) (mul_nonneg hq (hx _ (by omega))))
      (mul_nonneg hv (ih (by omega)))

theorem rowSum_step_bound (N : ℕ) (x : ℕ → ℝ) {u c v z : ℝ}
    (hu : 0≤u) (hc : 0≤c) (hv : 0≤v) (hv' : v<1)
    (hs : u+c=1-v) (hx : ∀ j<N,0≤x j) (hz : rowSum N x≤z) :
    rowSum N (realCoeffStep u c v x)≤z := by
  let y := realCoeffStep u c v x
  have hy : ∀ j<N,0≤y j := realCoeffStep_nonneg _ hu hc hv hx
  have hr (j : ℕ) : y j=u*x j+c*prevRow x j+v*prevRow y j := by
    cases j <;> simp [y,realCoeffStep,prevRow]
  have H : rowSum N y = u*rowSum N x+c*rowSum N (prevRow x)+v*rowSum N (prevRow y) := by
    unfold rowSum
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun j _=>hr j)
  have hx' := mul_le_mul_of_nonneg_left (rowSum_prev hx) hc
  have hy' := mul_le_mul_of_nonneg_left (rowSum_prev hy) hv
  have huc := mul_le_mul_of_nonneg_left hz (show 0≤u+c by positivity)
  rw [hs] at huc
  have he0 := congrArg (fun t : ℝ=>t*rowSum N x) hs
  have hspan : (1-v)*rowSum N y≤(1-v)*z := by nlinarith only [H,hx',hy',huc,he0]
  exact le_of_mul_le_mul_left hspan (sub_pos.mpr hv')

theorem innerPlus_first (u c v : ℝ) (j : ℕ) :
    realCoeffStep u c v (realInitialCoeffInner v) j =
      (if j=0 then u else if j=1 then c else 0) := by
  induction j with
  | zero => simp [realCoeffStep,realInitialCoeffInner]
  | succ j ih =>
    simp only [realCoeffStep,Nat.succ_ne_zero,ite_false]
    rw [ih]
    rcases j with _|j
    · simp [realInitialCoeffInner]; ring
    · cases j with
      | zero => simp [realInitialCoeffInner]; ring
      | succ j => simp [realInitialCoeffInner]

theorem innerPlus_rowSum_bound (N k : ℕ) {u c v : ℝ}
    (hu : 0≤u) (hc : 0≤c) (hv : 0≤v) (hv' : v<1) (hs : u+c=1-v) :
    let x := realCoeffLayers u c v (realInitialCoeffInner v) (k+1)
    (∀ j<N,0≤x j) ∧ rowSum N x≤1-v := by
  induction k with
  | zero =>
    refine ⟨fun j _=>by simp only [realCoeffLayers,innerPlus_first]; split_ifs <;> positivity,?_⟩
    unfold rowSum
    simp only [realCoeffLayers,innerPlus_first]
    rw [← hs]
    by_cases h0 : 0<N
    · induction N with
      | zero => contradiction
      | succ n ih =>
        cases n with
        | zero => simpa using (show u≤u+c from le_add_of_nonneg_right hc)
        | succ n =>
          cases n with
          | zero => simp [sum_range_succ]
          | succ n =>
            rw [sum_range_succ]
            have h1 : n+2≠1 := by omega
            simp only [Nat.succ_ne_zero,ite_false,h1,add_zero]
            exact ih (by omega)
    · have h : N=0 := by omega
      simp [h,add_nonneg hu hc]
  | succ k ih =>
    exact ⟨realCoeffStep_nonneg _ hu hc hv ih.1,
      rowSum_step_bound N _ hu hc hv hv' hs ih.1 ih.2⟩

theorem outerPlus_rowSum_bound (N k : ℕ) {u c v : ℝ}
    (hu : 0≤u) (hc : 0≤c) (hv : 0≤v) (hv' : v<1) (hs : u+c=1-v) :
    let x := realCoeffLayers u c v (fun j=>v^j) k
    (∀ j<N,0≤x j) ∧ rowSum N x≤1/(1-v) := by
  induction k with
  | zero => exact ⟨fun j _=>pow_nonneg hv _,rowSum_geom_bound N hv hv'⟩
  | succ k ih =>
    exact ⟨realCoeffStep_nonneg _ hu hc hv ih.1,
      rowSum_step_bound N _ hu hc hv hv' hs ih.1 ih.2⟩

end Response.SATSign
