import BookPrivateCavityBFLForwardNoiseMoving

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics

theorem bflTriangle_exp_budget {N m p δ ℓ ξ : ℝ}
    (hN : 0<N) (hm : 0<m) (hp : 0<p) (hξ : 0<ξ) (hξ1 : ξ≤1)
    (hbias : (4/3)*m/p^2 + 16*δ^2*N*m*ℓ + 24*N/p ≤ ξ*N*m/12) :
    let θ := ξ*p/(4096*N)
    let A := ξ*N*m/3
    0≤θ ∧ 24*θ*N≤p ∧
      -θ*A+θ*((4/3)*m/p^2+16*δ^2*N*m*ℓ+24*N/p)+384*θ^2*N^2*m/p
        ≤ -(ξ^2*p*m/32768) := by
  dsimp only
  let θ := ξ*p/(4096*N)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have heq : θ*N=ξ*p/4096 := by dsimp [θ]; field_simp ; ring
  have hv : 384*θ^2*N^2*m/p = (3/32)*(θ*(ξ*N*m)) := by
    dsimp [θ]
    field_simp
    ; ring
  have hend : θ*(ξ*N*m/8)=ξ^2*p*m/32768 := by
    dsimp [θ]
    field_simp
    ; ring
  refine ⟨hθ.le,?_ ,?_⟩
  · change 24*θ*N≤p
    have h := mul_le_mul_of_nonneg_right hξ1 hp.le
    rw [show 24*θ*N=24*(θ*N) by ring,heq]
    nlinarith only [h,hp]
  · change -θ*(ξ*N*m/3)+θ*((4/3)*m/p^2+16*δ^2*N*m*ℓ+24*N/p)+384*θ^2*N^2*m/p≤_
    rw [hv,←hend]
    have hB := mul_le_mul_of_nonneg_left hbias hθ.le
    have hP : 0 ≤ θ*(ξ*N*m) := by positivity
    linarith only [hB,hP]


theorem bflTriangle_bias_shift {x m p δ z ℓ ξ p₀ C : ℝ}
    (hx : 0<x) (hm : x^2*p/4≤m) (hp₀ : 0<p₀) (hp : p₀≤p)
    (hℓ : 0≤ℓ) (hδ : δ=C*z/p)
    (hS : (4/3)/(x*p₀) + 16*C^2*z^2*ℓ/p₀ + 96/(x^2*p₀) ≤ ξ*p/12) :
    (4/3)*m/p^2+16*δ^2*x*m*ℓ+24*x/p ≤ ξ*x*m/12 := by
  have hp' := hp₀.trans_le hp
  have hm' : 0<m := (show 0<x^2*p/4 by positivity).trans_le hm
  have he : ((4/3)*m/p^2+16*δ^2*x*m*ℓ+24*x/p)*p/(x*m) =
      (4/3)/(x*p)+16*C^2*z^2*ℓ/p+24/m := by
    rw [hδ]
    field_simp
    ; ring
  have h₁ : (4/3)/(x*p) ≤ (4/3)/(x*p₀) := by gcongr
  have h₂ : 16*C^2*z^2*ℓ/p ≤ 16*C^2*z^2*ℓ/p₀ := by gcongr
  have h₃ : 24/m ≤ 96/(x^2*p₀) := by
    have h := div_le_div_of_nonneg_left (show (0:ℝ)≤24 by norm_num)
      (show 0 < x^2*p₀/4 by positivity) ((by gcongr : x^2*p₀/4≤x^2*p/4).trans hm)
    convert h using 1
    field_simp ; ring
  have h := (add_le_add (add_le_add h₁ h₂) h₃).trans hS
  rw [← he] at h
  have hh := (div_le_iff₀ (show 0<x*m by positivity)).mp h
  have hfin := (le_div_iff₀ hp').mpr (by nlinarith only [hh] :
      ((4/3)*m/p^2+16*δ^2*x*m*ℓ+24*x/p)*p ≤ (ξ*x*m/12)*p)
  simpa only [mul_div_cancel_right₀ _ hp'.ne'] using hfin


theorem eventually_bflTriangle_exp_at_density {a γ b C : ℝ} (ha : 0<a)
    (hag : a<γ) (hgb : a+γ<2*b) :
    ∀ᶠ x : ℝ in atTop, ∀ p m ℓ : ℝ,
    let p₀ := x^(b-1/2)
    let z := x^(-γ)*p₀
    let ξ := x^(-a)*z/p
    let δ := C*z/p
    let θ := ξ*p/(4096*x)
    let A := ξ*x*m/3
    p₀≤p → p≤1 → x^2*p/4≤m → 0≤ℓ → ℓ≤2*Real.log x →
    0≤θ ∧ 24*θ*x≤p ∧
      (-θ*A+θ*((4/3)*m/p^2+16*δ^2*x*m*ℓ+24*x/p)+384*θ^2*x^2*m/p)
        ≤ -(x^(1+2*b-2*(a+γ))/131072) := by
  have h1r : 0 < 2*b-a-γ := by linarith
  have h2r : 0 < γ-a := by linarith
  have h3r : 0 < 1+2*b-a-γ := by linarith
  have H1 := (tendsto_rpow_atTop h1r).eventually_ge_atTop 48
  have H3 := (tendsto_rpow_atTop h3r).eventually_ge_atTop 3456
  have H2 := (isLittleO_log_rpow_atTop h2r).bound
    (show 0 < (1:ℝ)/(1152*(1+C^2)) by positivity)
  filter_upwards [H1,H2,H3,eventually_ge_atTop (1:ℝ)] with x h1 h2 h3 hx p m ℓ
  dsimp only
  intro hp0 hp1 hm hℓ0 hℓ1
  have hx0 : 0<x := by linarith
  let p₀ := x^(b-1/2)
  let z := x^(-γ)*p₀
  let y := x^(-a)*z
  let ξ := y/p
  let δ := C*z/p
  have hp₀ : 0<p₀ := by dsimp [p₀]; positivity
  have hp : 0<p := hp₀.trans_le hp0
  have hm₀ : 0<m := (show 0<x^2*p/4 by positivity).trans_le hm
  have hz : 0<z := by dsimp [z]; positivity
  have hy : 0<y := by dsimp [y]; positivity
  have hξ : 0<ξ := by dsimp [ξ]; positivity
  have hξ1 : ξ≤1 := (div_le_one hp).mpr <| calc
    y ≤ 1*(1*p₀) := by
      dsimp [y,z]
      exact mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
        (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)) hp₀.le)
        hz.le (by norm_num)
    _ ≤ p := by simpa only [one_mul] using hp0
  have h1' : x^(2*b-a-γ) = x*p₀*y := by
    dsimp [p₀,y,z]
    nth_rw 2 [← Real.rpow_one x]
    repeat rw [← Real.rpow_add hx0]
    congr 1; ring
  have h3' : x^(1+2*b-a-γ) = x^2*p₀*y := by
    dsimp [p₀,y,z]
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; push_cast; ring
  have hI : (4/3)/(x*p₀)≤y/36 := by
    apply (div_le_iff₀ (show 0<x*p₀ by positivity)).mpr
    rw [h1'] at h1
    nlinarith only [h1]
  have hIII : 96/(x^2*p₀)≤y/36 := by
    apply (div_le_iff₀ (show 0<x^2*p₀ by positivity)).mpr
    rw [h3'] at h3
    nlinarith only [h3]
  have hII : 16*C^2*z^2*ℓ/p₀≤y/36 := by
    have hR : x^(γ-a)*z^2/p₀ = y := by
      dsimp [y,z,p₀]
      field_simp
      simp only [sq]
      repeat rw [← Real.rpow_add hx0]
      congr 1 ; ring
    rw [Real.norm_of_nonneg (Real.log_nonneg hx),Real.norm_of_nonneg (by positivity)] at h2
    have hL : 16*C^2*ℓ ≤ x^(γ-a)/36 := by
      have h := mul_le_mul_of_nonneg_left hℓ1 (show 0≤16*C^2 by positivity)
      have hh2 : Real.log x*(1152*(1+C^2)) ≤ x^(γ-a) := by
        have hh := mul_le_mul_of_nonneg_right h2 (show 0≤1152*(1+C^2) by positivity)
        convert hh using 1
        field_simp
      nlinarith only [h,hh2,Real.log_nonneg hx]
    have h := mul_le_mul_of_nonneg_right hL (show 0≤z^2/p₀ by positivity)
    convert h using 1
    · ring
    · rw [←hR]; ring
  have hB := bflTriangle_bias_shift hx0 hm hp₀ hp0 hℓ0 (show δ=C*z/p from rfl) (show
      (4/3)/(x*p₀)+16*C^2*z^2*ℓ/p₀+96/(x^2*p₀)≤ξ*p/12 by
      have he : ξ*p=y := by dsimp [ξ]; field_simp
      rw [he]
      linarith only [hI,hII,hIII])
  have hBudget := bflTriangle_exp_budget hx0 hm₀ hp hξ hξ1 hB
  dsimp only at hBudget
  refine ⟨hBudget.1,hBudget.2.1,hBudget.2.2.trans ?_⟩
  have hScale : x^(1+2*b-2*(a+γ)) = x^2*y^2 := by
    dsimp [p₀,y,z]
    rw [← Real.rpow_natCast, sq]
    repeat rw [← Real.rpow_add hx0]
    congr 1 ; push_cast ; ring
  have hQ : ξ^2*p*m ≥ x^2*y^2/4 := calc
    _ ≥ ξ^2*p*(x^2*p/4) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by dsimp [ξ]; field_simp ; ring
  rw [hScale]
  linarith only [hQ]

end JSP960.BookPrivateCavity

