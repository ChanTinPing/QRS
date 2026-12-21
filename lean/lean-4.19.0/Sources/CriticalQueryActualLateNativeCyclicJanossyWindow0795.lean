module

public import CriticalQueryActualLateNativeCyclicJanossyPay
public import CriticalQueryActualLateNativeCyclicPhysicalPerronGate
@[expose] public section

/-! Cash out each distinct part of the moving-window physical
Janossy margin. The reach cutoff is a large constant times R^.41;
all other losses vanish with R at that fixed constant. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open scoped Topology Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativePlantedHorizon0795 (A R : ℝ) : ℕ := ⌈A*R^(41/100:ℝ)⌉₊

theorem native_cyclic_packet_rates_scale (R H ν : ℝ)
    (hR : 0<R) (hHi : H≤R^2)
    (hν : R^(-41/200:ℝ)/128≤1-ν) :
    let b := 12288/R^2
    b/(1-ν)≤1572864*R^(-359/200:ℝ) ∧
    H*b/(1-ν)≤1572864*R^(41/200:ℝ) := by
  dsimp only
  have hG : 0<R^(-41/200:ℝ)/128 := by positivity
  have h1 : 12288/R^2/(R^(-41/200:ℝ)/128)=1572864*R^(-359/200:ℝ) := by
    rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div,
      show R^(2:ℕ)=R^(2:ℝ) by exact (Real.rpow_natCast R 2).symm,←Real.rpow_add hR,
      div_eq_mul_inv,←Real.rpow_neg hR.le]
    norm_num
  constructor
  · exact (div_le_div_of_nonneg_left (by positivity) hG hν).trans_eq h1
  · have hCap : H*(12288/R^2)≤12288 := by
      have h := mul_le_mul_of_nonneg_right hHi (show 0≤12288/R^2 by positivity)
      exact h.trans_eq (by field_simp)
    refine ((div_le_div_of_nonneg_right hCap (hG.trans_le hν).le).trans
      (div_le_div_of_nonneg_left (by norm_num) hG hν)).trans_eq ?_
    rw [div_div_eq_mul_div,div_eq_mul_inv,←Real.rpow_neg hR.le]
    norm_num

theorem native_cyclic_packet_numeric_tails (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,
      let T := nativePlantedHorizon0795 A R
      let L := R^(21/100:ℝ)
      let M := ⌈L⌉₊
      let Δ := ⌈2*R⌉₊
      let N := R^2/4
      let C := 1572864
      L≤R/2 ∧ (M:ℝ)≤2*R^(21/100:ℝ) ∧
      (T:ℝ)≤(A+1)*R^(41/100:ℝ) ∧ A*R^(41/100:ℝ)≤(T:ℝ) ∧ 0<T ∧
      N+(T:ℝ)*Δ+L≤R^2/2 ∧
      L^2/(R/2)≤ε ∧
      (4/R)^3*(100000*R^(11/100:ℝ))+
        R^2*(1+2*R)*(C*R^(-359/200:ℝ))^2+
        C*R^(41/200:ℝ)/L≤ε ∧
      (T:ℝ)*((T:ℝ)*R^(1/200:ℝ)*((2*R)/N))≤ε := by
  have e0 := native_eventual_power_domination 2 (21/100) 1 (by norm_num)
  have e1 := native_eventual_power_domination (24*(A+1)) (141/100) 2 (by norm_num)
  have e2 := native_eventual_power_domination 8 (21/100) 2 (by norm_num)
  have e3 := native_eventual_power_domination (2/ε) (-29/50) 0 (by norm_num)
  have e4 := native_eventual_power_domination (3*6400000/ε) (-289/100) 0 (by norm_num)
  have e5 := native_eventual_power_domination (9*(1572864:ℝ)^2/ε) (-59/100) 0 (by norm_num)
  have e6 := native_eventual_power_domination (3*1572864/ε) (-1/200) 0 (by norm_num)
  have e7 := native_eventual_power_domination (8*(A+1)^2/ε) (-7/40) 0 (by norm_num)
  filter_upwards [e0,e1,e2,e3,e4,e5,e6,e7,eventually_ge_atTop (1:ℝ)] with R e0 e1 e2 e3 e4 e5 e6 e7 hR
  dsimp only
  let T := nativePlantedHorizon0795 A R
  let L := R^(21/100:ℝ)
  let M := ⌈L⌉₊
  let Δ := ⌈2*R⌉₊
  let N := R^2/4
  let C := (1572864:ℝ)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hL : 0<L := by unfold L; positivity
  have hL1 : 1≤L := Real.one_le_rpow hR (by norm_num)
  have htP : 0<A*R^(41/100:ℝ) := by positivity
  have hTL : A*R^(41/100:ℝ)≤(T:ℝ) := Nat.le_ceil _
  have hT0 : 0<T := Nat.cast_pos.mp (htP.trans_le hTL)
  have hTU : (T:ℝ)≤(A+1)*R^(41/100:ℝ) := by
    have hUp := Nat.ceil_lt_add_one htP.le
    change (T:ℝ)<_ at hUp
    have hOne : 1≤R^(41/100:ℝ) := Real.one_le_rpow hR (by norm_num)
    linarith only [hUp,hOne]
  have hΔU : (Δ:ℝ)≤3*R := by
    have hUp := Nat.ceil_lt_add_one (show 0≤2*R by positivity)
    change (Δ:ℝ)<_ at hUp
    linarith only [hUp,hR]
  have hM : (M:ℝ)≤2*L := by
    have hUp := Nat.ceil_lt_add_one hL.le
    change (M:ℝ)<_ at hUp
    linarith only [hUp,hL1]
  have hTD : (T:ℝ)*Δ≤3*(A+1)*R^(141/100:ℝ) := by
    refine (mul_le_mul hTU hΔU (by positivity) (by positivity)).trans_eq ?_
    calc
      _ = (3*(A+1))*(R^(41/100:ℝ)*R^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_add hR0]; norm_num
  have hRoom : N+(T:ℝ)*Δ+L≤R^2/2 := by
    rw [show R^(2:ℝ)=R^(2:ℕ) from Real.rpow_natCast R 2] at e1 e2
    unfold N
    change 8*L≤(R^2:ℝ) at e2
    linarith only [hTD,e1,e2]
  have hL2 : L^2/(R/2)=2*R^(-29/50:ℝ) := by
    unfold L
    rw [←Real.rpow_mul_natCast hR0.le]
    calc
      _ = 2*(R^((21/100:ℝ)*(2:ℕ))/R^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_sub hR0]; norm_num
  have hEta : L^2/(R/2)≤ε := by
    rw [hL2]
    rw [Real.rpow_zero] at e3
    have h := (div_le_iff₀ hε).mp (show 2*R^(-29/50:ℝ)/ε≤1 by simpa [div_mul_eq_mul_div] using e3)
    linarith only [h]
  have hErr₁ : (4/R)^3*(100000*R^(11/100:ℝ))=6400000*R^(-289/100:ℝ) := by
    calc
      _ = 6400000*(R^(11/100:ℝ)/R^(3:ℝ)) := by
        rw [show R^(3:ℝ)=R^(3:ℕ) from Real.rpow_natCast R 3]
        field_simp
        ring
      _ = _ := by rw [←Real.rpow_sub hR0]; norm_num
  have hErr₂ : R^2*(1+2*R)*(C*R^(-359/200:ℝ))^2≤3*C^2*R^(-59/100:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 1+2*R≤3*R by linarith only [hR]) (sq_nonneg R)) (sq_nonneg _)).trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast hR0.le]
    calc
      _ = (3*C^2)*(R^(3:ℝ)*R^((-359/200:ℝ)*(2:ℕ))) := by
        rw [show R^(3:ℝ)=R^(3:ℕ) from Real.rpow_natCast R 3]
        ring
      _ = _ := by rw [←Real.rpow_add hR0]; norm_num
  have hErr₃ : C*R^(41/200:ℝ)/L=C*R^(-1/200:ℝ) := by
    unfold L
    rw [mul_div_assoc,←Real.rpow_sub hR0]
    norm_num
  rw [Real.rpow_zero] at e4 e5 e6 e7
  have hε1 : (3*6400000)*R^(-289/100:ℝ)≤ε :=
    ((div_le_iff₀ hε).mp (by simpa [div_mul_eq_mul_div] using e4)).trans_eq (one_mul _)
  have hε2 : (9*C^2)*R^(-59/100:ℝ)≤ε :=
    ((div_le_iff₀ hε).mp (by simpa [C,div_mul_eq_mul_div] using e5)).trans_eq (one_mul _)
  have hε3 : 3*C*R^(-1/200:ℝ)≤ε :=
    ((div_le_iff₀ hε).mp (by simpa [C,div_mul_eq_mul_div] using e6)).trans_eq (one_mul _)
  have hSurp : (T:ℝ)*((T:ℝ)*R^(1/200:ℝ)*((2*R)/N))≤8*(A+1)^2*R^(-7/40:ℝ) := by
    have hN0 : 0<N := by unfold N; positivity
    have hK : (2*R)/N=8*R^(-1:ℝ) := by
      unfold N
      rw [Real.rpow_neg_one]
      field_simp
      ring
    rw [hK]
    have hp : (T:ℝ)^2≤((A+1)*R^(41/100:ℝ))^2 := pow_le_pow_left₀ (by positivity) hTU 2
    calc
      _ = (T:ℝ)^2*(R^(1/200:ℝ)*(8*R^(-1:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by
        rw [mul_pow,←Real.rpow_mul_natCast hR0.le]
        calc
          _ = 8*(A+1)^2*(R^((41/100:ℝ)*(2:ℕ))*(R^(1/200:ℝ)*R^(-1:ℝ))) := by ring
          _ = _ := by rw [←Real.rpow_add hR0,←Real.rpow_add hR0]; norm_num
  have hε4 : 8*(A+1)^2*R^(-7/40:ℝ)≤ε :=
    ((div_le_iff₀ hε).mp (by simpa [div_mul_eq_mul_div] using e7)).trans_eq (one_mul _)
  rw [Real.rpow_one] at e0
  refine ⟨(by linarith only [e0]),hM,hTU,hTL,hT0,hRoom,hEta,?_,hSurp.trans hε4⟩
  change _+R^2*(1+2*R)*(C*R^(-359/200:ℝ))^2+C*R^(41/200:ℝ)/L≤ε
  rw [hErr₁,hErr₃]
  linarith only [hErr₂,hε1,hε2,hε3]

#print axioms native_cyclic_packet_rates_scale
end
end JSP960.CriticalQuery.FixedSample

