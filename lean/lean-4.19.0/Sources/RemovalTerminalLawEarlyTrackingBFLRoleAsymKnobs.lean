module

public import BookJointSurvivalBFLPhysicalScalars
public import RemovalTerminalLawEarlyTrackingBFLRoleBudgetNumeric
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open Filter
open scoped Topology

noncomputable def bflRoleHostEps (N M : ℕ) (γ ηD : ℝ) : ℝ :=
  2*(N:ℝ)^(-ηD)+bflSignedWeight M 1 0*(N:ℝ)^(-γ)

noncomputable def bflRoleRowC (M : ℕ) : ℝ := 2*bflSignedWeight M 1 0+4

structure BFLRoleAsymKnobs (N M : ℕ) (γ a ηO ηD ηS : ℝ) : Prop where
  calibration : 2*(N:ℝ)^(-a)*(N:ℝ)^(-γ)≤1/512
  cζ : bflRoleRowC M*(N:ℝ)^(-γ)≤1
  hosts : 2*bflRoleHostEps N M γ ηD≤1
  outer : 2*(N:ℝ)^(-ηO)≤1/2
  widths : (N:ℝ)^(-γ)*(3*M:ℝ)*(3:ℝ)^(3*M)≤1/512
  forward : bflRoleRowC M*(2*bflRoleHostEps N M γ ηD)≤1/(16384*((6*M+2:ℕ):ℝ))
  side : bflRoleRowC M*(N:ℝ)^(-ηS)≤1/(16384*((6*M+2:ℕ):ℝ))
  pool : bflRoleRowC M*(4*(N:ℝ)^(-ηO)+32/(N:ℝ))≤1/(16384*((6*M+2:ℕ):ℝ))
  triang : 4*(N:ℝ)^(-a)≤1/(32768*((6*M+2:ℕ):ℝ))
  collision : 2*(N:ℝ)^(-(2/(M:ℝ)-γ))≤1/(32768*(((6*M+2:ℕ):ℝ)^2))
  curve : 12*(N:ℝ)^(-(3/2+1/(M:ℝ)-γ))≤1/(8192*(((6*M+2:ℕ):ℝ)^2))
  hostRound : (N:ℝ)^(-(2/(M:ℝ)-ηD))≤1/(((6*M+2:ℕ):ℝ)+1)

set_option maxHeartbeats 3500000 in
theorem eventually_bflRole_asym_knobs (M : ℕ) {γ a ηO ηD ηS : ℝ}
    (hγ : 0<γ) (ha : 0<a) (hηO : 0<ηO) (hηD : 0<ηD) (hηS : 0<ηS)
    (hk : γ<2/(M:ℝ)) (hk' : γ<3/2+1/(M:ℝ)) (hRound : ηD<2/(M:ℝ)) :
    ∀ᶠ N : ℕ in atTop,BFLRoleAsymKnobs N M γ a ηO ηD ηS := by
  let g := fun N : ℕ => (N:ℝ)^(-γ)
  let t := fun N : ℕ => (N:ℝ)^(-a)
  let o := fun N : ℕ => (N:ℝ)^(-ηO)
  let d := fun N : ℕ => (N:ℝ)^(-ηD)
  let s := fun N : ℕ => (N:ℝ)^(-ηS)
  let e := fun N : ℕ => bflRoleHostEps N M γ ηD
  let L := ((6*M+2:ℕ):ℝ)
  let C := bflRoleRowC M
  have hL : 0<L := by unfold L; positivity
  have H (b : ℝ) (hb : 0<b) : Tendsto (fun N : ℕ => (N:ℝ)^(-b)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  have hG : Tendsto g atTop (𝓝 0) := H _ hγ
  have hT : Tendsto t atTop (𝓝 0) := H _ ha
  have hO : Tendsto o atTop (𝓝 0) := H _ hηO
  have hD : Tendsto d atTop (𝓝 0) := H _ hηD
  have hS : Tendsto s atTop (𝓝 0) := H _ hηS
  have hInv : Tendsto (fun N : ℕ => (32:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_neg_one,div_eq_mul_inv] using
      (tendsto_const_nhds.mul (H 1 (by norm_num)) :
        Tendsto (fun N : ℕ => (32:ℝ)*(N:ℝ)^(-(1:ℝ))) atTop (𝓝 ((32:ℝ)*0)))
  have hE : Tendsto e atTop (𝓝 0) := by
    simpa [e,bflRoleHostEps] using (tendsto_const_nhds.mul hD).add (tendsto_const_nhds.mul hG)
  have A₁ : Tendsto (fun N => (2:ℝ)*t N*g N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hT).mul hG
  have A₂ : Tendsto (fun N => C*g N) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hG
  have A₃ : Tendsto (fun N => (2:ℝ)*e N) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hE
  have A₄ : Tendsto (fun N => (2:ℝ)*o N) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hO
  have A₅ : Tendsto (fun N => g N*(3*M:ℝ)*(3:ℝ)^(3*M)) atTop (𝓝 0) := by
    simpa using (hG.mul tendsto_const_nhds).mul tendsto_const_nhds
  have A₆ : Tendsto (fun N => C*(2*e N)) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul A₃
  have A₇ : Tendsto (fun N => C*s N) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hS
  have A₈ : Tendsto (fun N => C*(4*o N+32/(N:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hO).add hInv)
  have A₉ : Tendsto (fun N => (4:ℝ)*t N) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hT
  have A₁₀ : Tendsto (fun N : ℕ => (2:ℝ)*(N:ℝ)^(-(2/(M:ℝ)-γ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (H _ (sub_pos.mpr hk))
  have A₁₁ : Tendsto (fun N : ℕ => (12:ℝ)*(N:ℝ)^(-(3/2+1/(M:ℝ)-γ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (H _ (sub_pos.mpr hk'))
  have A₁₂ := H _ (sub_pos.mpr hRound)
  filter_upwards
    [A₁.eventually (eventually_le_nhds (show (0:ℝ)<1/512 by norm_num)),
    A₂.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num)),
    A₃.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num)),
    A₄.eventually (eventually_le_nhds (show (0:ℝ)<1/2 by norm_num)),
    A₅.eventually (eventually_le_nhds (show (0:ℝ)<1/512 by norm_num)),
    A₆.eventually (eventually_le_nhds (show 0<1/(16384*L) by positivity)),
    A₇.eventually (eventually_le_nhds (show 0<1/(16384*L) by positivity)),
    A₈.eventually (eventually_le_nhds (show 0<1/(16384*L) by positivity)),
    A₉.eventually (eventually_le_nhds (show 0<1/(32768*L) by positivity)),
    A₁₀.eventually (eventually_le_nhds (show 0<1/(32768*L^2) by positivity)),
    A₁₁.eventually (eventually_le_nhds (show 0<1/(8192*L^2) by positivity)),
    A₁₂.eventually (eventually_le_nhds (show 0<1/(L+1) by positivity))]
    with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩

end JSP960.RemovalTerminalLaw
