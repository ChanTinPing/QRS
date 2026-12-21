module

public import BookPrivateCavityBFLOuterScale
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw
open scoped Topology BigOperators

set_option maxHeartbeats 2300000 in
theorem eventually_outer_signed_numeric (M k h : ℕ) (hM : 3≤M)
    (hExp : 2*M+(M-2)*k≤2*M*h) (C : ℝ) (hC : 0≤C)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ))) :
    ∀ᶠ N : ℝ in atTop, ∀ (m₀ δ K μ : ℝ) (n : ℕ),
      let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
      let p (i : ℕ) := m i/m₀
      let U := N^h
      let A := N^(1/(6*(M:ℝ)))
      let ϑ := N^(1/(12*(M:ℝ)))
      let θ := ϑ/U
      let β := U*N^(-η)
      let S (i : ℕ) := (p i)^k
      let L (i : ℕ) := (1-δ)*(K*(m i)^2)*(m i)/3
      let r (i : ℕ) := 2*δ*(K*(m i)^2)
      let H (i : ℕ) := (μ+β)*S i
      let J (i : ℕ) := 3*k*(C*(U*S i)/A)+1
      let D (i : ℕ) := 3*k*H i/m i+H i*k*r i/L i
      let B (i : ℕ) := (H i*(k*r i+(k.choose 2:ℝ))/L i+H i*(k.choose 2:ℝ)*(3/m i)^2)/S (i+1)
      3<m n → 6*k≤m n → N≤m n → 0<K → N^(2/(M:ℝ))≤K*(m n)^2 →
      0≤δ → δ≤1/2 → δ≤N^(-γ) → 0≤μ → μ≤U →
      Real.log m₀-Real.log (m n)≤Real.log N →
      N^(-(1/2:ℝ)+1/(M:ℝ))≤p n →
      (1≤A ∧ (A^2)^(3*M)≤N ∧ 0≤θ ∧ 0≤β) ∧
      (∀ i<n, θ*J i≤S (i+1)) ∧
      (∑ i∈Finset.range n,(θ*B i+θ^2*J i*D i/(S (i+1))^2))≤θ*β/4 := by
  let P : ℕ := 6*M
  let q : ℝ := k.choose 2
  let v : ℝ := 3*k*C+1
  let adv : ℝ := v*72*k
  have hη' : η<1/(2*(P:ℝ)) := by
    dsimp [P]
    push_cast
    convert hηM using 2
    ring
  have hP : 3≤P := by dsimp [P]; omega
  have hB := eventually_harmonic_power_budget P hP (48*k) (24*q) (36*q) adv v
    (by positivity) (by positivity) (by positivity) (by dsimp [adv,v]; positivity) hη hηγ hη'
  filter_upwards [hB,eventually_ge_atTop (1:ℝ)] with N hBM hN
  intro m₀ δ K μ n
  dsimp only
  intro hm hmk hmn hK hKmin hδ hδ1 hδM hμ0 hμ hlog hp
  let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
  let p (i : ℕ) := m i/m₀
  let U := N^h
  let A := N^(1/(6*(M:ℝ)))
  let ϑ := N^(1/(12*(M:ℝ)))
  let θ := ϑ/U
  let β := U*N^(-η)
  let S (i : ℕ) := (p i)^k
  let L (i : ℕ) := (1-δ)*(K*(m i)^2)*(m i)/3
  let r (i : ℕ) := 2*δ*(K*(m i)^2)
  let H (i : ℕ) := (μ+β)*S i
  let J (i : ℕ) := 3*k*(C*(U*S i)/A)+1
  let D (i : ℕ) := 3*k*H i/m i+H i*k*r i/L i
  let B (i : ℕ) := (H i*(k*r i+q)/L i+H i*q*(3/m i)^2)/S (i+1)
  let ℓ := Real.log m₀-Real.log (m n)
  let d := K*(m n)^2
  let drift := 48*k*δ+24*q/d+36*q/(m n)
  have h0 : 0<N := by linarith
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hA : 0<A := by dsimp [A]; positivity
  have hA1 : 1≤A := by
    rw [←Real.rpow_zero N]
    dsimp [A]
    exact Real.rpow_le_rpow_of_exponent_le hN (by positivity)
  have hAN : A≤N := by
    dsimp [A]
    nth_rw 2 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN (by
      have hm3 : (3:ℝ)≤M := by exact_mod_cast hM
      apply (div_le_iff₀ (show 0<6*(M:ℝ) by positivity)).mpr
      linarith)
  have hAP : (A^2)^(3*M)=N := by
    dsimp [A]
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul h0.le]
    push_cast
    rw [show (1/(6*(M:ℝ)))*(2*(3*(M:ℝ)))=1 by field_simp; ring,Real.rpow_one]
  have hU : 0<U := by dsimp [U]; positivity
  have hθ : 0<θ := by dsimp [θ,ϑ]; positivity
  have hβ : 0≤β := by dsimp [β]; positivity
  have hβU : β≤U := by
    dsimp [β]
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hN (show -η≤0 by linarith)) hU.le
    simpa only [mul_one] using h
  have hμ2 : μ+β≤2*U := by linarith only [hμ,hβU]
  have hmlo (i : ℕ) : m n≤m i := by
    have hi : ((min i n:ℕ):ℝ)≤n := by exact_mod_cast min_le_right i n
    dsimp [m]
    rw [min_self]
    linarith only [hi]
  have hmhi (i : ℕ) : m i≤m₀ := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) (min i n)]
  have hm₀ : 0<m₀ := ((show (0:ℝ)<3 by norm_num).trans hm).trans_le (hmhi n)
  have hmi (i : ℕ) : 0<m i := ((show (0:ℝ)<3 by norm_num).trans hm).trans_le (hmlo i)
  have hp₀ (i : ℕ) : 0<p i := div_pos (hmi i) hm₀
  have hpN (i : ℕ) : N^(-(1/2:ℝ)+1/(M:ℝ))≤p i :=
    hp.trans (div_le_div_of_nonneg_right (hmlo i) hm₀.le)
  have hS0 (i : ℕ) : 0<S i := pow_pos (hp₀ i) _
  have hS2 (i : ℕ) (hi : i<n) : S i/2≤S (i+1) := by
    simpa only [S,p,m,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi),Nat.cast_succ,min_self]
      using outer_ratio_lower (m₀:=m₀) k i n hi (by simpa only [m,min_self] using hm)
        (by simpa only [m,min_self] using hmk)
  have hAs (i : ℕ) : A≤U*S i := hAN.trans (outer_exponent_scale hM hExp hN (hpN i))
  have hdi (i : ℕ) : d≤K*(m i)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hmi n).le (hmlo i) _) hK.le
  have hd : 0<d := mul_pos hK (pow_pos (hmi n) _)
  have hlog0 : 0≤ℓ := sub_nonneg.mpr (Real.log_le_log (hmi n) (hmhi n))
  have he : N^(2/(P:ℝ))≤d := by
    refine (Real.rpow_le_rpow_of_exponent_le hN ?_).trans hKmin
    dsimp [P]
    push_cast
    rw [show 2/(6*(M:ℝ))=(2/(M:ℝ))/6 by field_simp]
    have hh : (0:ℝ)≤2/M := by positivity
    linarith only [hh]
  have hEqA : N^(-1/(P:ℝ))=A⁻¹ := by
    dsimp [P,A]
    push_cast
    rw [← Real.rpow_neg h0.le]
    congr 1; ring
  have hEqT : N^(1/(2*(P:ℝ)))=ϑ := by
    dsimp [P,ϑ]
    push_cast
    congr 1; ring
  have HM := hBM δ d (m n) ℓ hδ hδM he hmn hlog0 hlog
  dsimp only at HM
  rw [hEqA,hEqT] at HM
  change ϑ*v*A⁻¹≤1/2 ∧ (ϑ*drift+ϑ^2*(adv*A⁻¹))*ℓ/3≤ϑ*N^(-η)/4 at HM
  have hStep (i : ℕ) (hi : i<n) := outer_one_step_numerical (k:=k) hA hC hU (hS0 i)
    (hS2 i hi) (hmi i) (mul_pos hK (pow_pos (hmi i) 2)) (add_nonneg hμ0 hβ) hμ2 hδ hδ1 (hAs i)
  have hSmall (i : ℕ) (hi : i<n) : θ*J i≤S (i+1) := by
    have hh := mul_le_mul_of_nonneg_left (hStep i hi).1 hθ.le
    have hEq : θ*(v*U*S i/A)=ϑ*v*A⁻¹*S i := by
      dsimp [θ]
      field_simp

    have hh' : θ*J i≤ϑ*v*A⁻¹*S i := hh.trans_eq hEq
    exact hh'.trans ((mul_le_mul_of_nonneg_right HM.1 (hS0 i).le).trans (by linarith only [hS2 i hi]))
  have hStepB (i : ℕ) (hi : i<n) :
      B i≤U*drift/m i := by
    refine (hStep i hi).2.1.trans ?_
    apply div_le_div_of_nonneg_right _ (hmi i).le
    apply mul_le_mul_of_nonneg_left _ hU.le
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact div_le_div_of_nonneg_left (by positivity) hd (hdi i)
    · exact div_le_div_of_nonneg_left (by positivity) (hmi n) (hmlo i)
  have hStepSum (i : ℕ) (hi : i<n) :
      θ*B i+θ^2*J i*D i/(S (i+1))^2 ≤
        (ϑ*drift+ϑ^2*(adv*A⁻¹))*(1/m i) := by
    have h1 := mul_le_mul_of_nonneg_left (hStepB i hi) hθ.le
    have h2 := mul_le_mul_of_nonneg_left (hStep i hi).2.2 (sq_nonneg θ)
    rw [←mul_div_assoc,←mul_assoc (θ^2)] at h2
    refine (add_le_add h1 h2).trans_eq ?_
    dsimp [θ,adv,v]
    field_simp [hU.ne',hA.ne',(hmi i).ne']

  have hHarm := bflNoise_harmonic_mass m₀ n (show 0<m₀-3*(n:ℝ) by
    have HH : m n=m₀-3*(n:ℝ) := by simp [m]
    rw [←HH]
    exact hmi n)
  have hHar : ∑ i∈Finset.range n,1/m i ≤ ℓ/3 := by
    refine le_trans ?_ (by simpa only [ℓ,m,min_self] using hHarm)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    simp only [m,min_eq_left (Finset.mem_range.mp hi).le]
  refine ⟨⟨hA1,hAP.le,hθ.le,hβ⟩,hSmall,?_⟩
  have hco : 0≤ϑ*drift+ϑ^2*(adv*A⁻¹) := by dsimp [ϑ,drift,adv,v]; positivity
  calc
    _ ≤ ∑ i∈Finset.range n,(ϑ*drift+ϑ^2*(adv*A⁻¹))*(1/m i) :=
      Finset.sum_le_sum fun i hi => hStepSum i (Finset.mem_range.mp hi)
    _ = (ϑ*drift+ϑ^2*(adv*A⁻¹))*(∑ i∈Finset.range n,1/m i) := by rw [Finset.mul_sum]
    _ ≤ (ϑ*drift+ϑ^2*(adv*A⁻¹))*(ℓ/3) := mul_le_mul_of_nonneg_left hHar hco
    _ ≤ θ*β/4 := by
      have hEq : θ*β=ϑ*N^(-η) := by dsimp [θ,β]; field_simp
      rw [hEq,←mul_div_assoc]
      exact HM.2

end JSP960.BookPrivateCavity

