module

public import CriticalQueryTrueResidualForestHostScale
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestHostField (H : Finset X) (A : X→X→ℝ) (D : ℝ) (t : ForestShape) (x : X) : ℝ :=
  (forestHostDegree H A x/D)^t.width

def forestHostRootFactor (H : Finset X) (A : X→X→ℝ) (D : ℝ) (t : ForestShape) : ℝ :=
  forestExpect H (forestHostStationary H A) (fun x=>
    D/forestHostDegree H A x * (forestHostField H A D t x *
      (forestScaled H (forestHostStationary H A) (forestHostTransition H A) (forestHostField H A D) t).2 x))

/-- Actual symmetrized host count, with all nonroot constants and exactly
one separate root correction. The ambient graph outside H is immaterial. -/
theorem forest_host_count_factor (H : Finset X) (A : X→X→ℝ) (D : ℝ) (t : ForestShape)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hA : ∀ x ∈ H,∀ y ∈ H,0≤A x y) (hd : ∀ x ∈ H,0<forestHostDegree H A x)
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D) :
    (∑ x ∈ H,forestHostHom H A t x) / ((H.card:ℝ)*D^t.mass) =
      (forestNormFactors H (forestHostStationary H A) (forestHostTransition H A) (forestHostField H A D) t).prod *
      forestHostRootFactor H A D t := by
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let phi := forestHostField H A D
  let S := forestScaled H w P phi t
  have hZ : 0 < ∑ y ∈ H,forestHostDegree H A y := by rw [hav]; positivity
  have hw : ∀ x ∈ H,0≤w x := fun x hx=>div_nonneg (hd x hx).le hZ.le
  have hw1 : ∑ x ∈ H,w x=1 := forest_host_stationary_sum H A hZ.ne'
  have hP : ∀ x ∈ H,∀ y ∈ H,0≤P x y := fun x hx y hy=>div_nonneg (hA x hx y hy) (hd x hx).le
  have hP1 : ∀ x ∈ H,∑ y ∈ H,P x y=1 := fun x hx=>forest_host_transition_sum H A x (hd x hx).ne'
  have hphi : ∀ s x,x ∈ H → 0 < phi s x := fun s x hx=>pow_pos (div_pos (hd x hx) hD) _
  have he : (∑ x ∈ H,forestHostHom H A t x) =
      D^t.mass*S.1*(∑ x ∈ H,phi t x*S.2 x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [forest_host_hom_normalized H A D hD.ne' (fun x hx=>(hd x hx).ne') t x hx]
    change D^t.mass*phi t x*forestRaw H P phi t x=_
    rw [forest_raw_eq_scaled_on H w P phi hw hw1 hP hP1 hphi t x hx]
    change _ = D^t.mass*S.1*(phi t x*S.2 x)
    ring
  have hr : (∑ x ∈ H,phi t x*S.2 x)/(H.card:ℝ) = forestHostRootFactor H A D t :=
    forest_stationary_root_compensation H A D (fun x=>phi t x*S.2 x)
      hD.ne' hN.ne' hav (fun x hx=>(hd x hx).ne')
  rw [he,←hr,←forest_normalizer_factor_list H w P phi t]
  change D^t.mass*S.1*(∑ x ∈ H,phi t x*S.2 x)/((H.card:ℝ)*D^t.mass) =
    S.1*((∑ x ∈ H,phi t x*S.2 x)/(H.card:ℝ))
  field_simp [hD.ne',hN.ne']
  ring

/-- Bound on the local hom-count log error conditional on per-node estimates;
the induced-count correction is separate. -/
theorem forest_host_count_log_error (H : Finset X) (A : X→X→ℝ) (D : ℝ) (t : ForestShape)
    (q qRoot : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hA : ∀ x ∈ H,∀ y ∈ H,0≤A x y) (hd : ∀ x ∈ H,0<forestHostDegree H A x)
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hLocal : ∀ z ∈ forestNormFactors H (forestHostStationary H A) (forestHostTransition H A)
        (forestHostField H A D) t,1/2≤z ∧ |z-1|≤q)
    (hRoot : 1/2≤forestHostRootFactor H A D t ∧ |forestHostRootFactor H A D t-1|≤qRoot) :
    |Real.log ((∑ x ∈ H,forestHostHom H A t x)/((H.card:ℝ)*D^t.mass))|≤
      (t.mass:ℝ)*(2*q)+2*qRoot := by
  let l := forestNormFactors H (forestHostStationary H A) (forestHostTransition H A)
    (forestHostField H A D) t
  let z := forestHostRootFactor H A D t
  have hl : l.length=t.mass := forest_normalizer_factor_count H _ _ _ t
  have hpos : ∀ t : List ℝ, (∀ x ∈ t,1/2≤x) → 0<t.prod := by
    intro t
    induction t with
    | nil => simp
    | cons a t ih =>
      intro h
      rw [List.prod_cons]
      exact mul_pos (by have ha := h a (by simp); linarith)
        (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))
  rw [forest_host_count_factor H A D t hD hN hA hd hav]
  change |Real.log (l.prod*z)|≤_
  have hz : 0<z := by have hh := hRoot.1; change 1/2≤z at hh; linarith
  rw [Real.log_mul (hpos l (fun x hx=>(hLocal x hx).1)).ne' hz.ne']
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [←hl]
    exact forest_list_log_budget l q hLocal
  · exact (forest_log_near_one z hRoot.1).trans (mul_le_mul_of_nonneg_left hRoot.2 (by norm_num))

end
end JSP960.CriticalQuery.FixedSample
