module

public import BookPrivateCavityBFLForwardSideAbs
public import BookPrivateCavityThinWheelInstantiation
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter
open scoped Topology

/-- Choosing theta=N^(1/(2M)) gives an exponential probability with
polynomially small side-core relative error whenever eta<min(gamma,1/(2M)). -/
theorem eventually_side_harmonic_numeric (M q v : ℕ) (hM : 3≤M)
    {gamma eta : ℝ} (heta : 0<eta) (hEg : eta<gamma)
    (hEm : eta<1/(2*(M:ℝ))) :
    ∀ᶠ N : ℝ in atTop, ∀ eps Dmin mMin ℓ : ℝ,
      0≤eps → eps≤N^(-gamma) → N^(2/(M:ℝ))≤Dmin → N≤mMin →
      0≤ℓ → ℓ≤Real.log N →
      let θ := N^(1/(2*(M:ℝ)));
      let a := N^(-eta);
      let xi := N^(-1/(M:ℝ));
      let B := 48*(q:ℝ)*eps+24*(q:ℝ)^2/Dmin+36*(q:ℝ)^2/mMin;
      let V := 72*(q:ℝ)*(3*(v:ℝ)+1)*xi;
      θ*(3*(v:ℝ)+1)*xi≤1/2 ∧
      (θ*B+θ^2*V)*ℓ/3≤θ*a/4 := by
  have hm3 : (3:ℝ)≤M := by exact_mod_cast hM
  have hm : (0:ℝ)<M := by linarith
  let b := 1/(2*(M:ℝ))
  have hb : 0<b := by positivity
  have hBsmall : b≤1 := by
    unfold b
    exact (div_le_iff₀ (show 0<(2:ℝ)*M by positivity)).mpr (by norm_num; linarith)
  let ρ := min (gamma-eta) (b-eta)
  have hρ : 0<ρ := lt_min (by linarith) (by linarith)
  let C := 48*(q:ℝ)+24*(q:ℝ)^2+36*(q:ℝ)^2+72*(q:ℝ)*(3*(v:ℝ)+1)
  have hC : 0≤C := by unfold C; positivity
  have hLog := Asymptotics.IsLittleO.bound (isLittleO_log_rpow_atTop hρ)
    (show 0<1/(4*(C+1)) by positivity)
  have hT := (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hb) :
      Tendsto (fun N : ℝ => (3*(v:ℝ)+1)*N^(-b)) atTop (𝓝 ((3*(v:ℝ)+1)*0)))
  have hT' := hT.eventually (eventually_le_nhds (show (3*(v:ℝ)+1)*0<1/2 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),hLog,hT'] with N hN hLogN hTopo
  intro eps Dmin mMin ℓ hep hepB hDb hMb hℓ hℓL
  have hNp : 0<N := by linarith
  have hD : 0<Dmin := (Real.rpow_pos_of_pos hNp _).trans_le hDb
  have hmp : 0<mMin := hNp.trans_le hMb
  let θ := N^b
  let a := N^(-eta)
  let xi := N^(-1/(M:ℝ))
  let B := 48*(q:ℝ)*eps+24*(q:ℝ)^2/Dmin+36*(q:ℝ)^2/mMin
  let V := 72*(q:ℝ)*(3*(v:ℝ)+1)*xi
  have hθ : 0<θ := Real.rpow_pos_of_pos hNp _
  have ha : 0<a := Real.rpow_pos_of_pos hNp _
  have he : θ*xi = N^(-b) := by
    unfold θ xi
    rw [← Real.rpow_add hNp]
    congr 1
    unfold b
    ring
  have hTsmall : θ*(3*(v:ℝ)+1)*xi≤1/2 := by
    rw [show θ*(3*(v:ℝ)+1)*xi=(3*(v:ℝ)+1)*(θ*xi) by ring,he]
    exact hTopo
  refine ⟨hTsmall,?_⟩
  have hγρ : ρ + eta ≤ gamma := by linarith [min_le_left (gamma-eta) (b-eta)]
  have hβρ : ρ + eta ≤ b := by linarith [min_le_right (gamma-eta) (b-eta)]
  let Z := N^(-(ρ+eta))
  have hZ : 0≤Z := Real.rpow_nonneg hNp.le _
  have hεZ : eps≤Z := hepB.trans
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hγρ]))
  have hbD : b ≤ (2:ℝ)/(M:ℝ) := by
    unfold b
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by norm_num) hm.le
  have hDinv : Dmin⁻¹≤Z := by
    refine ((inv_le_inv₀ hD (Real.rpow_pos_of_pos hNp _)).mpr hDb).trans ?_
    rw [← Real.rpow_neg hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hβρ,hbD])
  have hMinv : mMin⁻¹≤Z := by
    refine ((inv_le_inv₀ hmp hNp).mpr hMb).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hβρ,hBsmall])
  have hVZ : θ*V ≤ 72*(q:ℝ)*(3*(v:ℝ)+1)*Z := by
    unfold V
    rw [show θ*(72*(q:ℝ)*(3*(v:ℝ)+1)*xi)=72*(q:ℝ)*(3*(v:ℝ)+1)*(θ*xi) by ring,he]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hβρ])) (by positivity)
  have hBZ : B+θ*V≤C*Z := by
    unfold B C
    rw [div_eq_mul_inv (24*(q:ℝ)^2),div_eq_mul_inv (36*(q:ℝ)^2),
      add_mul,add_mul,add_mul]
    exact add_le_add
      (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hεZ (by positivity))
          (mul_le_mul_of_nonneg_left hDinv (by positivity)))
        (mul_le_mul_of_nonneg_left hMinv (by positivity))) hVZ
  rw [Real.norm_of_nonneg (Real.log_nonneg hN),Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)] at hLogN
  have hProd : Z*N^ρ=a := by unfold Z a; rw [← Real.rpow_add hNp]; congr 1; ring
  have h1 : (θ*B+θ^2*V)*ℓ/3 ≤ θ*(C*Z)*ℓ/3 := by
    rw [show θ*B+θ^2*V=θ*(B+θ*V) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBZ hθ.le) hℓ) (by norm_num)
  have h2 : θ*(C*Z)*ℓ/3 ≤ θ*(C*Z)*((1/(4*(C+1)))*N^ρ)/3 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hℓL.trans hLogN) (by positivity)) (by norm_num)
  have h3 : θ*(C*Z)*((1/(4*(C+1)))*N^ρ)/3 ≤ θ*a/4 := by
    rw [show θ*(C*Z)*((1/(4*(C+1)))*N^ρ)/3 = θ*a*(C/(C+1))/12 by
      rw [← hProd]
      field_simp [show C + 1 ≠ 0 by positivity]; ring]
    have hh : C/(C+1)≤1 := (div_le_one₀ (by positivity)).mpr (by linarith)
    have he := mul_le_mul_of_nonneg_left hh (mul_nonneg hθ.le ha.le)
    linarith only [he,show 0≤θ*a by positivity]
  exact h1.trans (h2.trans h3)

end JSP960.BookPrivateCavity

