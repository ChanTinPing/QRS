module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDenomCorrections
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedExchange
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedBudget
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_mixed_denom_second_correction {T : Type*} (A : Finset T)
    (F : T→DegreeGateParameterJet) (a N P : ℝ) (hP : 0≤P)
    (hV : ∀ t∈A,(F t).v a≤1/2) (hN : ∑ t∈A,|(F t).d a|≤N)
    (hOrd : ∀ t∈A,|(F t).d a|≤P) :
    ∑ t∈A,|degreeGateLogDenomDD (F t).v (F t).d (F t).dd a-(F t).dd a/(1-(F t).v a)|≤4*P*N := by
  let L := fun t=>(F t).d a/(1-(F t).v a)
  have H := degree_gate_mixed_bounded_divisor A (fun t=>(F t).d a) (fun t=>1-(F t).v a) N P hP
    (fun t ht=>by linarith [hV t ht]) hN hOrd
  have heq (t : T) : degreeGateLogDenomDD (F t).v (F t).d (F t).dd a-(F t).dd a/(1-(F t).v a)=L t*L t := by
    unfold degreeGateLogDenomDD L
    rw [add_sub_cancel_left,←div_pow,pow_two]
  simp_rw [heq]
  exact (degree_gate_abs_mixed_product A L L (2*P) (2*N) (by positivity) H.2 H.1).trans_eq (by ring)

theorem degree_gate_mixed_denom_third_correction {T : Type*} (A : Finset T)
    (F : T→DegreeGateParameterJet) (a N₁ N₂ P₁ P₂ : ℝ) (hP₁ : 0≤P₁) (hP₂ : 0≤P₂)
    (hV : ∀ t∈A,(F t).v a≤1/2)
    (hN₁ : ∑ t∈A,|(F t).d a|≤N₁) (hN₂ : ∑ t∈A,|(F t).dd a|≤N₂)
    (hOrd₁ : ∀ t∈A,|(F t).d a|≤P₁) (hOrd₂ : ∀ t∈A,|(F t).dd a|≤P₂) :
    ∑ t∈A,|degreeGateLogDenomDDD (F t).v (F t).d (F t).dd (F t).ddd a-(F t).ddd a/(1-(F t).v a)|
      ≤12*P₁*N₂+16*P₁^2*N₁ := by
  let L := fun t=>(F t).d a/(1-(F t).v a)
  let U := fun t=>(F t).dd a/(1-(F t).v a)
  have HL := degree_gate_mixed_bounded_divisor A (fun t=>(F t).d a) (fun t=>1-(F t).v a) N₁ P₁ hP₁
    (fun t ht=>by linarith [hV t ht]) hN₁ hOrd₁
  have HU := degree_gate_mixed_bounded_divisor A (fun t=>(F t).dd a) (fun t=>1-(F t).v a) N₂ P₂ hP₂
    (fun t ht=>by linarith [hV t ht]) hN₂ hOrd₂
  have heq (t : T) : degreeGateLogDenomDDD (F t).v (F t).d (F t).dd (F t).ddd a-(F t).ddd a/(1-(F t).v a)
      =3*(L t*U t)+2*((L t)^2*L t) := by
    let c := 1-(F t).v a
    change (F t).ddd a/c+3*(F t).d a*(F t).dd a/c^2+2*((F t).d a)^3/c^3-(F t).ddd a/c
      =3*((F t).d a/c*((F t).dd a/c))+2*(((F t).d a/c)^2*((F t).d a/c))
    simp only [div_eq_mul_inv,mul_pow,inv_pow]
    ring
  simp_rw [heq]
  have hL₂ (t : T) (ht : t∈A) : |(L t)^2|≤(2*P₁)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (HL.2 t ht) 2
  have hProd := degree_gate_abs_mixed_product A L U (2*P₁) (2*N₂) (by positivity) HL.2 HU.1
  have hCube := degree_gate_abs_mixed_product A (fun t=>(L t)^2) L ((2*P₁)^2) (2*N₁) (by positivity) hL₂ HL.1
  calc
    _ ≤ ∑ t∈A, (|(3:ℝ)*(L t*U t)|+|(2:ℝ)*((L t)^2*L t)|) := sum_le_sum fun _ _=>abs_add_le _ _
    _ = 3*(∑ t∈A,|L t*U t|)+2*(∑ t∈A,|(L t)^2*L t|) := by
      rw [sum_add_distrib]
      simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤3 by norm_num),abs_of_nonneg (show (0:ℝ)≤2 by norm_num),mul_sum]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hProd (by norm_num)) (mul_le_mul_of_nonneg_left hCube (by norm_num))).trans_eq (by ring)

end
end JSP960.BookPrivateCavity
