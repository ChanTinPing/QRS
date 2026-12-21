module

public import BookPrivateCavityBFLSharedRows
@[expose] public section

/-! Uniform scalar margins at the literal shared accepted horizon,
independent of signed strip roles and stochastic first exits. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity Filter
open scoped Topology
noncomputable section

structure SharedBFLPhysicalScalar (N M : ℕ) (γ : ℝ) (i : ℕ) : Prop where
  pLower : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ)) ≤ sharedBFLp N i
  pPos : 0 < sharedBFLp N i
  pOne : sharedBFLp N i ≤ 1
  massLower : (N:ℝ)^2 * sharedBFLp N i/4 ≤ bflStripMass (N.choose 2:ℝ) i
  massPower : (N:ℝ)^(3/2+1/(M:ℝ))/4 ≤ bflStripMass (N.choose 2:ℝ) i
  massThree : 3 < bflStripMass (N.choose 2:ℝ) i
  degreeLower : (N:ℝ)^(1/2+1/(M:ℝ)) ≤ (N:ℝ)*sharedBFLp N i
  DLower : (N:ℝ)^(2/(M:ℝ)) ≤ sharedBFLD N i
  ζPos : 0 < sharedBFLζ N M γ i
  ζUpper : sharedBFLζ N M γ i ≤ (N:ℝ)^(-γ)
  DζLower : (N:ℝ)^(2/(M:ℝ)-γ) ≤ sharedBFLD N i*sharedBFLζ N M γ i
  rateOverζ : (3/bflStripMass (N.choose 2:ℝ) i)/sharedBFLζ N M γ i ≤
    12*(N:ℝ)^(-(3/2+1/(M:ℝ)-γ))

set_option maxHeartbeats 950000 in
theorem sharedBFL_physical_scalar_at {N M i : ℕ} (hN : 16 ≤ N) (hi : i ≤ sharedBFLH N)
    (hMcut : 1/(M:ℝ) ≤ 1/10000000000) (γ : ℝ) :
    SharedBFLPhysicalScalar N M γ i := by
  let x : ℝ := N
  let α : ℝ := -(1/2:ℝ)+1/(M:ℝ)
  let m₀ : ℝ := (N.choose 2:ℝ)
  let m := bflStripMass m₀ i
  let p := sharedBFLp N i
  let D := sharedBFLD N i
  let ζ := sharedBFLζ N M γ i
  let q := x^(-γ)*x^α
  have hn₁ : (1:ℝ) ≤ x := by unfold x; exact_mod_cast (show 1 ≤ N by omega)
  have hn16 : (16:ℝ) ≤ x := by unfold x; exact_mod_cast hN
  have hn₀ : 0 < x := by linarith
  have hm₀ : 0 < m₀ := by
    unfold m₀
    exact_mod_cast Nat.choose_pos (show 2 ≤ N by omega)
  have hML : x^2/4 ≤ m₀ := (sharedBFL_cutoff_numerics (by omega : 12 ≤ N) hMcut).2.1
  have hpLo : x^α ≤ p := sharedBFL_density_ceil (by omega) hi hMcut
  have hp : 0 < p := (Real.rpow_pos_of_pos hn₀ _).trans_le hpLo
  have hpOne : p ≤ 1 := (div_le_one hm₀).mpr (by
    change m₀-3*(i:ℝ) ≤ m₀
    linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hmEq : m = m₀*p := by
    have hpDef : p = m/m₀ := rfl
    rw [hpDef]
    field_simp [hm₀.ne']
  have hmLo : x^2*p/4 ≤ m := by
    rw [hmEq,show x^2*p/4=(x^2/4)*p by ring]
    exact mul_le_mul_of_nonneg_right hML hp.le
  have hmPower : x^(3/2+1/(M:ℝ))/4 ≤ m := by
    calc
      _ = x^2*x^α/4 := by
        rw [←Real.rpow_two,←Real.rpow_add hn₀]
        congr 2
        unfold α
        ring
      _ ≤ x^2*p/4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpLo (sq_nonneg _)) (by norm_num)
      _ ≤ _ := hmLo
  have hThree : 3 < m := by
    have hM : 0 ≤ 1/(M:ℝ) := by positivity
    have hh := Real.rpow_le_rpow_of_exponent_le hn₁
      (show (1:ℝ) ≤ 3/2+1/(M:ℝ) by linarith)
    rw [Real.rpow_one] at hh
    have hh' := (hn16.trans hh).trans (by linarith : x^(3/2+1/(M:ℝ)) ≤ 4*m)
    linarith
  have hDg : x^(1/2+1/(M:ℝ)) ≤ x*p := by
    calc
      _ = x^((1:ℝ)+α) := by congr 1; unfold α; ring
      _ = x*x^α := by rw [Real.rpow_add hn₀,Real.rpow_one]
      _ ≤ x*p := mul_le_mul_of_nonneg_left hpLo hn₀.le
  have hDLo : x^(2/(M:ℝ)) ≤ D := by
    have hD : D = x*p^2 := rfl
    rw [hD]
    calc
      _ = x^((1:ℝ)+α*(2:ℕ)) := by congr 1; unfold α; push_cast; ring
      _ = x*(x^α)^2 := by rw [Real.rpow_add hn₀,Real.rpow_one,Real.rpow_mul hn₀.le,Real.rpow_natCast]
      _ ≤ x*p^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hn₀.le _) hpLo 2) hn₀.le
  obtain ⟨hζ,hζHi⟩ := sharedBFL_zeta_bound (γ:=γ) (by omega : 12 ≤ N) hi hMcut
  have hq : 0 < q := by unfold q; positivity
  have hζEq : ζ=q/p := rfl
  have hDζ : x^(2/(M:ℝ)-γ) ≤ D*ζ := by
    have hD : D=x*p^2 := rfl
    rw [hD,hζEq,show x*p^2*(q/p)=x*p*q by field_simp [hp.ne']]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpLo hn₀.le) hq.le
    calc
      _ = x^((1+α)+(-γ+α)) := by congr 1; unfold α; ring
      _ = x*x^α*q := by rw [Real.rpow_add hn₀ (1+α) (-γ+α),Real.rpow_add hn₀ 1 α,Real.rpow_one]; unfold q; rw [←Real.rpow_add hn₀ (-γ) α]
      _ ≤ _ := hh
  have hRate : (3/m)/ζ ≤ 12*x^(-(3/2+1/(M:ℝ)-γ)) := by
    have hqEq : q = x^(-γ+α) := (Real.rpow_add hn₀ (-γ) α).symm
    calc
      _ = 3/(m₀*q) := by rw [hmEq,hζEq]; field_simp [hm₀.ne',hp.ne',hq.ne']
      _ ≤ 3/((x^2/4)*q) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hML hq.le)
      _ = _ := by
        rw [show (x^2/4)*q = (x^2*q)/4 by ring,hqEq,←Real.rpow_two,←Real.rpow_add hn₀,
          show (2:ℝ)+(-γ+α)=3/2+1/(M:ℝ)-γ by unfold α; ring,
          Real.rpow_neg hn₀.le]
        ring
  exact ⟨hpLo,hp,hpOne,hmLo,hmPower,hThree,hDg,hDLo,hζ,hζHi,hDζ,hRate⟩

theorem eventually_sharedBFL_physical_scalars (M : ℕ) (hMcut : 1/(M:ℝ) ≤ 1/10000000000)
    (γ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ sharedBFLH N, SharedBFLPhysicalScalar N M γ i :=
  (eventually_ge_atTop 16).mono (fun _ hN _ hi => sharedBFL_physical_scalar_at hN hi hMcut γ)

end
end JSP960.BookJointSurvival.Timeline
