module

public import TrueFourCycleDirectActualGateIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.OffPathEnvelope
noncomputable section

private theorem direct_cell_rearrange_factors (x y a b c d e : ℝ) :
    x*y*(81*(1521*a)*b*c*d*e) = (x*y*(81*1521*b*a*d*e))*c := by ring

private theorem direct_cell_weighted_sum (x a b c d : ℝ) :
    x*(2*a+4*b+12*c+4*d) = 2*(x*a)+4*(x*b)+12*(x*c)+4*(x*d) := by ring

private theorem direct_cell_combine_constants (a b c d e f g h i t : ℝ) :
    2*((96*a*b)*c*d)+4*(e*f)+12*((81*1521*g*h)*i+6*t)+4*t =
      (192*a*b)*c*d+(4*e)*f+(12*81*1521*g*h)*i+76*t := by ring

set_option exponentiation.threshold 1520 in
set_option maxHeartbeats 350000 in
/-- Aggregate compact numerical rate for one exact S cell and one live
rim. Retain the strong small clipped envelope on the clean summand,
but do not require it on structural/nuisance and intrinsic charges. -/
theorem direct_exact_cell_scale
    (n L S k : ℕ) (hn : 1≤n) (hL : 1≤L) (hL₄ : L≤4)
    (hS : S≤6) (hChord : L+1≤S)
    (q p D η B c C : ℝ)
    (hq : 0≤q) (hq₁ : q≤1) (hp : 0≤p) (hp₁ : p≤1) (hη : 0≤η) (hη₁ : η≤3)
    (hB : 0≤B) (hC : 0≤C) (hc : 0≤c) (hCap : B≤C*benchmark D 1)
    (hD : (n:ℝ)^(2/10000000000:ℝ)≤D) (hDmax : D≤n) (hDu : D≤4*(n:ℝ)^(2/10000000000:ℝ))
    (hPool : (n:ℝ)*q^2≤(11/10:ℝ)*D)
    (hQ : q≤3*(n:ℝ)^(-(1:ℝ)/2+1/10000000000))
    (hP : p≤c*(n:ℝ)^(-(1:ℝ)/2))
    (hK : ((k+4:ℕ):ℝ)≤(n:ℝ)^(1/8000:ℝ)) (hDc : 1+2*D≤(n:ℝ)^(1/8000:ℝ)) :
    let N := (n:ℝ)
    let clean := q^S*B^(L-1)*((1+η)^3*benchmark D 1*timeBudget D)
    let dirty := directDirtySeries N q D η S
    let nuisance :=
      4*N^(-20:ℝ)+2*N^(-16:ℝ)+81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
        q^(S+1)*(1+2*D)^1520*Real.exp (3*(N*q^2)*((1+η)^2*timeBudget D))
    let R := p^(4-L)*(2*clean+4*dirty+12*nuisance+4*N^(-23:ℝ))
    N^4*R ≤
      (192*C^(L-1)*c^(4-L))*N^(3/2-1/10000000000:ℝ)*Real.log (3*N)+
      (4*directDirtySeriesConst c L)*N^(21/20:ℝ)+
      (12*81*1521*3^(L+2)*c^(4-L))*N^(71/50:ℝ)+76*N^(-12:ℝ) := by
  intro N clean dirty nuisance R
  have hN : 1≤N := by dsimp only [N]; exact_mod_cast hn
  have hn₀ : 0<N := lt_of_lt_of_le zero_lt_one hN
  have hD₀ : 0<D := (Real.rpow_pos_of_pos hn₀ _).trans_le hD
  have hb : 0≤benchmark D 1 := (benchmark_pos hD₀.le (by norm_num)).le
  have hT : 0≤timeBudget D := by
    unfold timeBudget
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hEta : (1+η)^2≤16 := (pow_le_pow_left₀ (by linarith) (show 1+η≤4 by linarith) 2).trans_eq (by norm_num)
  have hQ1 : q^S≤q^(L+1) := pow_le_pow_of_le_one hq hq₁ hChord
  have hQ2 : q^(S+1)≤q^(L+2) := pow_le_pow_of_le_one hq hq₁ (by omega)
  have hClean := direct_clean_chord_paid_rate N q p D η c B C L hL hL₄ hN hq hp hc
    hη hη₁ hB hC hD hDmax hPool hQ hP hCap
  have hClean' : N^4*p^(4-L)*clean≤
      (96*C^(L-1)*c^(4-L))*N^(3/2-1/10000000000:ℝ)*Real.log (3*N) := by
    refine le_trans ?_ hClean
    dsimp only [clean]
    calc
      _ ≤ N^4*p^(4-L)*(q^(L+1)*B^(L-1)*((1+η)^3*benchmark D 1*timeBudget D)) := by
        gcongr
      _ = _ := by ac_rfl
  have hDirty := direct_dirty_with_live_chord_rate N q p D η c S L hN hq hq₁ hp hc
    hD₀ hη hη₁ hL₄ hS hChord hPool hDu hQ hP
  have hWP := nonincident_full_depth_joint_poly n q D ((1+η)^2) k hN hD₀ hPool hEta hK hDc
  have hNuis : N^4*p^(4-L)*nuisance ≤
      (81*1521*3^(L+2)*c^(4-L))*N^(71/50:ℝ)+6*N^(-12:ℝ) := by
    have hN₁ : N^4*p^(4-L)*(81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
          q^(S+1)*(1+2*D)^1520*Real.exp (3*(N*q^2)*((1+η)^2*timeBudget D))) ≤
        N^4*q^(L+2)*p^(4-L)*((81*1521:ℝ)*N^(3227/8000:ℝ)) := by
      let W := (81:ℝ)*1521*((k+4:ℕ):ℝ)^160*((k+1:ℕ):ℝ)^1520*
        (1+2*D)^1520*Real.exp (3*(N*q^2)*((1+η)^2*timeBudget D))
      have hW : 0≤W := by unfold W; positivity
      calc
        _ = (N^4*p^(4-L)*W)*q^(S+1) := by
          unfold W
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact direct_cell_rearrange_factors (N^4) (p^(4-L)) (((k+1:ℕ):ℝ)^1520)
            (((k+4:ℕ):ℝ)^160) (q^(S+1)) ((1+2*D)^1520)
            (Real.exp (3*(N*q^2)*((1+η)^2*timeBudget D)))
        _ ≤ (N^4*p^(4-L)*W)*q^(L+2) :=
          mul_le_mul_of_nonneg_left hQ2 (mul_nonneg (by positivity) hW)
        _ = (N^4*q^(L+2)*p^(4-L))*W := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left hWP (by positivity)
    have hN₂ := nonincident_four_root_mass_power n q p 3 c (81*1521) L hN hL₄
      hq hp (by norm_num) hc (by norm_num) hQ hP
    have hf : p^(4-L)≤1 := pow_le_one₀ hp hp₁
    have ht : N^(-20:ℝ)≤N^(-16:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hx : N^4*N^(-16:ℝ)=N^(-12:ℝ) := by
      rw [←Real.rpow_natCast N 4,←Real.rpow_add hn₀]
      norm_num
    have hTail : N^4*p^(4-L)*(4*N^(-20:ℝ)+2*N^(-16:ℝ))≤6*N^(-12:ℝ) := by
      calc
        _ ≤ N^4*1*(6*N^(-16:ℝ)) := by
          gcongr
          linarith
        _ = _ := by rw [←hx]; ring
    unfold nuisance
    rw [mul_add]
    exact (add_le_add hTail (hN₁.trans hN₂)).trans_eq (add_comm _ _)
  have hRaw : N^4*p^(4-L)*N^(-23:ℝ)≤N^(-12:ℝ) := by
    have h := pow_le_one₀ hp hp₁ (n:=4-L)
    calc
      _ ≤ N^4*1*N^(-23:ℝ) := by gcongr
      _ = N^(-19:ℝ) := by rw [mul_one,←Real.rpow_natCast N 4,←Real.rpow_add hn₀]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  dsimp only [R]
  rw [←mul_assoc, direct_cell_weighted_sum]
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hClean' (by norm_num))
    (mul_le_mul_of_nonneg_left hDirty (by norm_num)))
    (mul_le_mul_of_nonneg_left hNuis (by norm_num)))
    (mul_le_mul_of_nonneg_left hRaw (by norm_num))).trans_eq ?_
  exact direct_cell_combine_constants (C^(L-1)) (c^(4-L)) (N^(3/2-1/10000000000:ℝ))
    (Real.log (3*N)) (directDirtySeriesConst c L) (N^(21/20:ℝ))
    (3^(L+2)) (c^(4-L)) (N^(71/50:ℝ)) (N^(-12:ℝ))

end
end JSP960.TrueFourCycle
