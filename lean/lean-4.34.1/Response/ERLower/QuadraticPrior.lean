module

public import Response.ERLower.CenteredAbsence
public import Response.ERLower.BadSector
@[expose] public section

/-! The short cutoff-independent route pays a quadratic price in the
bare normalizer only. No posterior lower-tail event is used. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

theorem quadratic_prior_charge (ps qs : List (Letter k)) (hq : 0<Channel.Z qs) :
    tiltedSquare ps qs ≤
      4*((∑ a,(rawLetter ps a-rawLetter qs a)^2)+(Channel.Z ps-Channel.Z qs)^2)/(Channel.Z qs)^2 := by
  let z := Channel.Z ps
  let zq := Channel.Z qs
  let D := ∑ a,(rawLetter ps a-rawLetter qs a)^2
  have hD : 0≤D := sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : 0≤z := (channel_z_mem _).1
  have hq' : 0<zq := hq
  have hc (a : Option (Fin k)) : numerator qs qs a=0 := by
    unfold numerator normalizedLetter
    rw [div_mul_cancel₀ _ hq.ne',sub_self]
  have hnum := numerator_delta ps qs qs
  simp_rw [hc,sub_zero] at hnum
  have hnum' : (∑ a,(numerator ps qs a)^2)≤2*(D+(z-zq)^2) := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normalized_sq_le qs) (by norm_num : (0:ℝ)≤2))
      (sq_nonneg (z-zq))
    change (∑ a,(numerator ps qs a)^2)≤2*D+2*(∑ a,(normalizedLetter qs a)^2)*(z-zq)^2 at hnum
    linarith only [hnum,h]
  by_cases h : zq/2≤z
  · have hp : 0<z := by linarith
    rw [tilted_numerator ps qs hq]
    change (∑ a,(numerator ps qs a)^2)/(z*zq)≤4*(D+(z-zq)^2)/zq^2
    refine (div_le_div_of_nonneg_right hnum' (mul_nonneg hp.le hq'.le)).trans ?_
    have hh : zq^2/2≤z*zq := by nlinarith only [mul_le_mul_of_nonneg_right h hq'.le]
    refine (div_le_div_of_nonneg_left (by positivity : 0≤2*(D+(z-zq)^2)) (by positivity) hh).trans_eq ?_
    field_simp
    ring
  · have hL : tiltedSquare ps qs≤1 := by
      unfold tiltedSquare
      have hu : z/zq≤1/2 := (div_le_iff₀ hq').mpr (by linarith [lt_of_not_ge h])
      have hh := mul_le_mul (show z/zq≤1/2 from hu) (normalized_distance_le ps qs)
        (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num : (0:ℝ)≤1/2)
      linarith only [hh]
    refine hL.trans ?_
    change 1≤4*(D+(z-zq)^2)/zq^2
    rw [le_div_iff₀ (sq_pos_of_pos hq')]
    have he : zq/2≤zq-z := by linarith [lt_of_not_ge h]
    have H := pow_le_pow_left₀ (show 0≤zq/2 by positivity) he 2
    nlinarith only [H,hD]

def barePowerPrice (k j : ℕ) := 2*(1+(floorPrice k)^j/(k:ℝ)^2)

theorem bare_normalizer_sq (ps : List (Letter k)) (hk : 2≤k)
    (hp : ∀ p∈ps,∀ a,p.p a≤1/(k:ℝ)) :
    1/(Channel.Z ps)^2≤barePowerPrice k ps.length := by
  let b := (k:ℝ)*(1-1/(k:ℝ))^ps.length
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hb : 0<b := mul_pos hk' (pow_pos (reciprocal_floor hk) _)
  have hA (a : Fin k) : (1-1/(k:ℝ))^ps.length≤Channel.A ps a :=
    A_floor ps a (reciprocal_floor hk).le (fun p h => sub_le_sub_left (hp p h a) _)
  have hsum := sum_le_sum (s:=univ) (fun a _ => hA a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hsb : b≤missingSum ps := hsum
  have hms : 0≤missingSum ps := sum_nonneg (fun a _ => hit_nn ps a)
  have hz : b/(1+b)≤Channel.Z ps := by
    refine le_trans ?_ (Z_missing_lower ps)
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith only [hsb]
  have hz' : 0<Channel.Z ps := (div_pos hb (by positivity)).trans_le hz
  have hOne : 1/(Channel.Z ps)≤1+1/b := by
    have HH := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (div_pos hb (by positivity)) hz
    refine HH.trans_eq ?_
    field_simp
    ring
  have hTwo := pow_le_pow_left₀ (div_nonneg (by norm_num) hz'.le) hOne 2
  have hBound : (1+1/b)^2≤2*(1+(1/b)^2) := by nlinarith only [sq_nonneg (1-1/b)]
  have hR : 1/(Channel.Z ps)^2 = (1/(Channel.Z ps))^2 := by simp
  rw [hR]
  refine hTwo.trans (hBound.trans_eq ?_)
  have hF : (1/b)^2=(floorPrice k)^ps.length/(k:ℝ)^2 := by
    simp only [b,floorPrice,mul_inv_rev,mul_pow,inv_pow,div_eq_mul_inv,← pow_mul]
    rw [Nat.mul_comm ps.length 2,one_pow,one_mul]
  unfold barePowerPrice
  rw [hF]

end Response.ERLower

#print axioms Response.ERLower.quadratic_prior_charge
#print axioms Response.ERLower.bare_normalizer_sq
