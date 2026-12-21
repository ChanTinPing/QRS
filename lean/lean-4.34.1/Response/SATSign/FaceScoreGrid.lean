module

public import Response.SATSign.FaceInt
@[expose] public section

namespace Response.SATSign
open Set

theorem loss_sqrt_factored {b n m : ℝ} (hm : 0≤m) :
    loss b n (m^2-n^2) = ((2/3-b)*m+(1/3-b)*n)*(m-n)^2 := by
  unfold loss
  rw [show n^2+(m^2-n^2)=m^2 by ring, Real.sqrt_sq hm]

theorem loss_deriv_sqrt_factored {b n m : ℝ} (hm : 0<m) :
    deriv (loss b n) (m^2-n^2) =
      (m-n)*((2-3*b)*m-b*n)/(2*m) := by
  have h : 0<n^2+(m^2-n^2) := by rw [show n^2+(m^2-n^2)=m^2 by ring]; positivity
  rw [loss_deriv_formula h,show n^2+(m^2-n^2)=m^2 by ring, Real.sqrt_sq hm.le]
  field_simp [hm.ne']
  ring

theorem loss_mono_nonneg {b n : ℝ} (hb : 0≤b) (hb' : b<1/2) (hn : 0<n) :
    MonotoneOn (loss b n) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact (by unfold loss; fun_prop : Continuous (loss b n)).continuousOn
  · intro x hx
    have hx' : 0≤x := interior_subset hx
    exact (loss_deriv (by positivity : 0<n^2+x)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0≤x := interior_subset hx
    have h := (loss_deriv_strictMono hb hb' hn (l:=0) (u:=x) le_rfl).monotoneOn
      (show 0∈Icc 0 x from ⟨le_rfl,hx'⟩) (show x∈Icc 0 x from ⟨hx',le_rfl⟩) hx'
    rwa [lossDeriv_zero hn] at h



theorem gridLossFloor_sound {E b n W m : ℤ} (hE : 0<E) (hW : 0<W) (hm : 0≤m) :
    (gridLossFloor E b n W m : ℝ) ≤
      (E:ℝ)^4 * (loss ((b:ℝ)/E) ((n:ℝ)/E) (((m:ℝ)/E)^2-((n:ℝ)/E)^2)/(W:ℝ)) := by
  unfold gridLossFloor
  apply (floor_le_div _ (show 0<3*W by positivity)).trans
  rw [loss_sqrt_factored (by positivity)]
  push_cast
  have hEr : (E:ℝ)≠0 := by positivity
  have hWr : (W:ℝ)≠0 := by positivity
  apply le_of_eq
  field_simp

theorem gridSlopeFloor_sound {E b n W m : ℤ} (hE : 0<E) (hW : 0<W) (hm : 0<m)
    (hscale : (E^2/2)*2=E^2) :
    let V := (E:ℝ)^4 * (deriv (loss ((b:ℝ)/E) ((n:ℝ)/E))
      (((m:ℝ)/E)^2-((n:ℝ)/E)^2)/(W:ℝ))
    (gridSlopeFloor E b n W m : ℝ) ≤ V ∧ V ≤ (gridSlopeFloor E b n W m : ℝ)+1 := by
  have hEr : (E:ℝ)≠0 := by positivity
  have hWr : (W:ℝ)≠0 := by positivity
  have hmR : (m:ℝ)≠0 := by positivity
  have hU : (E:ℝ)^4 * (deriv (loss ((b:ℝ)/E) ((n:ℝ)/E))
      (((m:ℝ)/E)^2-((n:ℝ)/E)^2)/(W:ℝ)) =
     ((((m-n)*((2*E-3*b)*m-b*n)*(E^2/2):ℤ):ℝ))/((m*W:ℤ):ℝ) := by
    rw [loss_deriv_sqrt_factored (by positivity)]
    push_cast
    have hcoef : ((E^2/2 : ℤ):ℝ)=(E:ℝ)^2/2 := by
      apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).2
      exact_mod_cast hscale
    rw [hcoef]
    field_simp
  rw [hU]
  exact ⟨floor_le_div _ (mul_pos hm hW),by
    have hh := div_sub_one_lt_floor ((m-n)*((2*E-3*b)*m-b*n)*(E^2/2)) (mul_pos hm hW)
    unfold gridSlopeFloor
    linarith⟩


/-- Evaluate the original loss and its first derivative at the actual centre,
with only one directed integer square root. -/
theorem gridCenter_eval {E P Q b n W p : ℤ} (hE : 0<E) (hP : 0<P) (hQ : 0<Q)
    (hPQ : P*Q=E^2) (hb : 0≤b) (hb' : 2*b<E) (hn : 0<n) (hW : 0<W) (hp : 0≤p)
    (hscale : (E^2/2)*2=E^2) :
    let m := gridCenterRoot n p Q
    let y := (p:ℝ)/P
    let L := weightedLoss ((b:ℝ)/E) (fun _ : Unit=>(n:ℝ)/E) (fun _ : Unit=>(W:ℝ)) ()
    let D := weightedLossD ((b:ℝ)/E) (fun _ : Unit=>(n:ℝ)/E) (fun _ : Unit=>(W:ℝ)) ()
    (gridLossFloor E b n W m : ℝ)≤(E:ℝ)^4*L y ∧
    (gridSlopeFloor E b n W m : ℝ)≤(E:ℝ)^4*D y ∧
    (E:ℝ)^4*D y≤(gridSlopeFloor E b n W (m+1) : ℝ)+1 := by
  let m := gridCenterRoot n p Q
  have hnm : n≤m := by
    unfold m gridCenterRoot floorSqrtInt
    have hz : 0≤n^2+p*Q := add_nonneg (sq_nonneg n) (mul_nonneg hp hQ.le)
    have hC : n.toNat^2≤(n^2+p*Q).toNat := by
      have h : (((n.toNat)^2 : ℕ):ℤ)≤((n^2+p*Q).toNat:ℤ) := by
        rw [Int.toNat_of_nonneg hz,Int.natCast_pow,Int.toNat_of_nonneg hn.le]
        exact le_add_of_nonneg_right (mul_nonneg hp hQ.le)
      exact_mod_cast h
    have hR : n.toNat≤Nat.sqrt (n^2+p*Q).toNat := Nat.le_sqrt.2 (by simpa [pow_two] using hC)
    nth_rw 1 [← Int.toNat_of_nonneg hn.le]
    exact_mod_cast hR
  have hEr : 0<(E:ℝ) := by positivity
  have hPr : 0<(P:ℝ) := by positivity
  have hWr : 0<(W:ℝ) := by positivity
  have hNr : 0<(n:ℝ)/E := by positivity
  have hbR : 0≤(b:ℝ)/E := by positivity
  have hbR' : (b:ℝ)/E<1/2 := (div_lt_iff₀ hEr).2 (by
    have hh : 2*(b:ℝ)<(E:ℝ) := by exact_mod_cast hb'
    linarith)
  let m₀ : ℝ := Real.sqrt ((n:ℝ)^2+(p:ℝ)*Q)
  have hbnds : (m:ℝ)≤m₀ ∧ m₀≤(m:ℝ)+1 := by
    simpa [m,m₀,gridCenterRoot] using
      (floorSqrtInt_bounds (show 0≤n^2+p*Q by positivity))
  have hml : 0<(m:ℝ) := by exact_mod_cast hn.trans_le hnm
  have hpq : (P:ℝ)*(Q:ℝ)=(E:ℝ)^2 := by exact_mod_cast hPQ
  have hh : (m₀/E)^2-((n:ℝ)/E)^2=(p:ℝ)/P := by
    rw [div_pow,div_pow,← sub_div]
    have hs : m₀^2=(n:ℝ)^2+(p:ℝ)*(Q:ℝ) := Real.sq_sqrt (by positivity)
    rw [hs,add_sub_cancel_left,← hpq]
    field_simp
  let l := ((m:ℝ)/E)^2-((n:ℝ)/E)^2
  let u := (((m+1:ℤ):ℝ)/E)^2-((n:ℝ)/E)^2
  have hl : 0≤l := sub_nonneg.mpr (pow_le_pow_left₀ hNr.le (div_le_div_of_nonneg_right (by exact_mod_cast hnm) hEr.le) 2)
  have hly : l≤(p:ℝ)/P := by
    rw [← hh]
    exact sub_le_sub_right (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hbnds.1 hEr.le) 2) _
  have hyu : (p:ℝ)/P≤u := by
    rw [← hh]
    exact sub_le_sub_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hbnds.2) hEr.le) 2) _
  have hmono := (loss_deriv_strictMono hbR hbR' hNr (l:=0) (u:=u) le_rfl).monotoneOn
  have hd₁ := hmono ⟨hl,hly.trans hyu⟩ ⟨hl.trans hly,hyu⟩ hly
  have hd₂ := hmono ⟨hl.trans hly,hyu⟩ ⟨hl.trans (hly.trans hyu),le_rfl⟩ hyu
  have hL := loss_mono_nonneg hbR hbR' hNr hl (hl.trans hly) hly
  refine ⟨(gridLossFloor_sound hE hW (show 0≤m from (hn.trans_le hnm).le)).trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL hWr.le) (by positivity)
  · exact (gridSlopeFloor_sound hE hW (hn.trans_le hnm) hscale).1.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd₁ hWr.le) (by positivity))
  · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd₂ hWr.le) (by positivity)).trans
      (gridSlopeFloor_sound hE hW (show 0<m+1 by exact lt_trans (hn.trans_le hnm) (by omega)) hscale).2

end Response.SATSign
