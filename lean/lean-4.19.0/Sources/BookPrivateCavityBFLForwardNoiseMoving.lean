module

public import BookPrivateCavityBFLForwardNoiseLoss
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real
open scoped Topology

/-- Exact cancellation of path-dependent density in the normalized
noise variance. The moving relative tolerance is ζ = N^-γ p_M/p,
with p_M=N^(-1/2+1/M), and A=N^ε/(Np²). -/
theorem bflNoise_moving_density_power (M : ℕ) {N p ε γ : ℝ}
    (hN : 0<N) (hp : N^(-(1/2:ℝ)+1/(M:ℝ))≤p) :
    let pc := N^(-(1/2:ℝ)+1/(M:ℝ));
    let A := N^ε/(N*p^2);
    let ζ := N^(-γ)*pc/p;
    A/ζ^2=N^(ε+2*γ-2/(M:ℝ)) ∧ A/ζ≤N^(ε+γ-2/(M:ℝ)) := by
  dsimp only
  let pc := N^(-(1/2:ℝ)+1/(M:ℝ))
  let A := N^ε/(N*p^2)
  let ζ := N^(-γ)*pc/p
  have hpc : 0<pc := Real.rpow_pos_of_pos hN _
  have hp0 := hpc.trans_le hp
  have hpow : N*pc^2=N^(2/(M:ℝ)) := by
    unfold pc
    rw [←Real.rpow_natCast,←Real.rpow_mul hN.le]
    nth_rw 1 [←Real.rpow_one N]
    rw [←Real.rpow_add hN]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hγ : 0<N^(-γ) := Real.rpow_pos_of_pos hN _
  have hD : 0<N*p^2 := by positivity
  have hζ : 0<ζ := by unfold ζ; positivity
  constructor
  · change A/ζ^2=_
    have H : A/ζ^2=N^ε/(N*pc^2*(N^(-γ))^2) := by unfold A ζ; field_simp
    rw [H,hpow,← Real.rpow_natCast (N^(-γ)),←Real.rpow_mul hN.le,
      ←Real.rpow_add hN,← Real.rpow_sub hN]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  · change A/ζ≤_
    have H : A/ζ=N^ε/(N*pc*p*N^(-γ)) := by unfold A ζ; field_simp
    rw [H]
    have hcomp : N*pc^2*N^(-γ)≤N*pc*p*N^(-γ) := by
      rw [pow_two,←mul_assoc N pc pc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hγ.le
    refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _) (by positivity) hcomp).trans_eq ?_
    rw [hpow,← Real.rpow_add hN,← Real.rpow_sub hN]
    congr 1
    ring

theorem bflNoise_moving_window_N_budget (M : ℕ) (C : ℝ) (hC : 0≤C)
    {ε γ θpow : ℝ} (hγ : 0≤γ) (_hθ : 0<θpow)
    (hθmax : θpow<2/(M:ℝ)-ε-2*γ) :
    ∀ᶠ N : ℝ in atTop, ∀ p : ℝ,
      N^(-(1/2:ℝ)+1/(M:ℝ))≤p →
      let pc := N^(-(1/2:ℝ)+1/(M:ℝ));
      let A := N^ε/(N*p^2);
      let ζ := N^(-γ)*pc/p;
      let θ := N^θpow;
      2*θ*(C*A/ζ)≤1 ∧ θ^2*(C*A/ζ^2)*Real.log N≤θ/16 := by
  let d := 2/(M:ℝ)-ε-2*γ-θpow
  have hd : 0<d := by dsimp [d]; linarith
  have hE : -(d+γ)<0 := by linarith
  have hT := (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (show 0<d+γ by linarith)) :
    Tendsto (fun N : ℝ => (2*C)*N^(-(d+γ))) atTop (𝓝 ((2*C)*0)))
  have hT' := hT.eventually (eventually_le_nhds (show 2*C*0<1 by norm_num))
  have hL := (isLittleO_log_rpow_atTop hd).bound (show 0<1/(16*(C+1)) by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hT',hL] with N hN hA hLog
  intro p hp
  dsimp only
  have hNp : 0<N := by linarith
  have ⟨hv,hj⟩ := bflNoise_moving_density_power M (ε:=ε) (γ:=γ) hNp hp
  let A := N^ε/(N*p^2)
  let ζ := N^(-γ)*N^(-(1/2:ℝ)+1/(M:ℝ))/p
  let θ := N^θpow
  have hθ0 : 0<θ := by positivity
  have hl0 := Real.log_nonneg hN
  constructor
  · change 2*θ*(C*A/ζ)≤1
    rw [show 2*θ*(C*A/ζ)=(2*C)*(θ*(A/ζ)) by ring]
    have H := mul_le_mul_of_nonneg_left hj hθ0.le
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
    unfold θ
    rw [← Real.rpow_add hNp]
    rw [show θpow+(ε+γ-2/(M:ℝ))= -(d+γ) by unfold d; ring]
    exact hA
  · change θ^2*(C*A/ζ^2)*Real.log N≤θ/16
    rw [show θ^2*(C*A/ζ^2)*Real.log N=θ*(C*(θ*(A/ζ^2))*Real.log N) by ring,
      show A/ζ^2=N^(ε+2*γ-2/(M:ℝ)) from hv]
    have hProd : θ*N^(ε+2*γ-2/(M:ℝ))=N^(-d) := by
      unfold θ d
      rw [← Real.rpow_add hNp]
      congr 1
      ring
    rw [hProd]
    rw [Real.norm_of_nonneg hl0,Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)] at hLog
    have hB : (C*N^(-d))*Real.log N≤(1:ℝ)/16 := by
      have hE := mul_le_mul_of_nonneg_left hLog (show 0≤C*N^(-d) by positivity)
      refine hE.trans ?_
      rw [show (C*N^(-d))*(1/(16*(C+1))*N^d)=
        (C/(16*(C+1)))*(N^(-d)*N^d) by ring,
        ← Real.rpow_add hNp,neg_add_cancel,Real.rpow_zero,mul_one]
      apply (div_le_iff₀ (show 0<16*(C+1) by positivity)).mpr
      linarith
    exact (mul_le_mul_of_nonneg_left hB hθ0.le).trans_eq (by ring)

end JSP960.BookPrivateCavity

