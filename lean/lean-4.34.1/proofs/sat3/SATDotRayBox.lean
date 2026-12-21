module

public import SATDotRayPrior
public import SATDotNorthInteger
@[expose] public section

/-! The actual channel in the middle strip, without pruning or a
stationarity assumption, is enclosed by the same integer box as in the
two-ray arithmetic. Its coordinates share one old prior. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open MeasureTheory Finset
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)

def rayX (ν : ChannelLaw) (i : RayIndex) :=
  jointDefect prior ν (rayS i) (rayT i)

def rayOld (i : RayIndex) := gramOldMoment prior (rayK i)
def rayWeight (i : RayIndex) := 1/(rayV i:ℝ)
def rayBeta (i : RayIndex) := roundedBeta (rayS i) (rayT i)

private theorem ray_prior_box (i : RayIndex) :
    0 < decodeZ rayY (rayD i) ∧ decodeZ rayY (rayD i) ≤ rayOld i ∧
      rayOld i ≤ decodeZ rayY (rayN i) := by
  obtain ⟨hp,hl,hu⟩ := ray_prior (k:=rayK i)
    (by unfold rayK; omega) (by unfold rayK rayS rayT; omega)
  have hd (a : ℕ) : decodeZ rayY (100*(a:ℤ)) = (a:ℝ) / 10^10 := by
    norm_num [decodeZ,rayY]
    ring
  unfold rayD rayN
  rw [hd,hd]
  exact ⟨by positivity,hl,hu⟩

theorem ray_prior_bound (i : RayIndex) :
    0 < rayOld i ∧ rayOld i ≤ decodeZ rayY (rayN i) :=
  ⟨(ray_prior_box i).1.trans_le (ray_prior_box i).2.1,(ray_prior_box i).2.2⟩

private theorem ray_mono (ν : ChannelLaw) {s t a b : ℕ} (hs : a ≤ s) (ht : b ≤ t) :
    mixed ν s t ≤ mixed ν a b := by
  unfold mixed mono
  apply integral_mono
  · exact compact_int (by fun_prop)
  · exact compact_int (by fun_prop)
  · intro x
    exact mul_le_mul (pow_le_pow_of_le_one x.2.property.1 x.2.property.2 hs)
      (pow_le_pow_of_le_one x.1.property.1 x.1.property.2 ht)
      (pow_nonneg x.1.property.1 _) (pow_nonneg x.2.property.1 _)

private theorem ray_prior_power {ν : ChannelLaw} (hc : Calibrated prior ν) (t : ℕ) :
    mixed ν 1 t = gramOldMoment prior (t+1) := by
  have he := (hc (fun x => x.val^t) (by fun_prop)).2
  simpa only [mixed,mono,gramOldMoment,pow_one,pow_succ',pow_zero,mul_one] using he

private theorem ray_cap {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hκ : 0.74 ≤ physicalKappa rate ν) (hM : mixed ν 2 0 ≤ 0.393)
    {q : RayBand} (hu : mixed ν 2 0 ≤ (q.1.2:ℝ) / 100000) (i : RayIndex) :
    mixed ν (rayS i+2) (rayT i) ≤ decodeZ rayY (rayCap q i) := by
  have m := ray_mono (s:=rayS i+2) (t:=rayT i) (a:=2) (b:=0) ν (by omega) (by omega)
  have u := ray_mono (s:=rayS i+2) (t:=rayT i) (a:=1) (b:=rayT i) ν (by omega) le_rfl
  rw [ray_prior_power hc] at u
  obtain ⟨_,_,hp⟩ := ray_prior (k:=rayT i+1) (by omega) (by unfold rayT; omega)
  obtain ⟨h5,h3,_⟩ := selected_middle_padded_inputs hc hκ hM
  rw [decodeZ,rayCap,le_div_iff₀ (by norm_num [rayY])]
  simp only [Int.cast_min,le_min_iff]
  refine ⟨?_,?_,?_⟩
  · norm_num [rayY]
    linarith only [m,hu]
  · norm_num [rayY]
    linarith only [u,hp]
  · split
    · rename_i he
      norm_num [rayY]
      linarith only [h5 (rayS i+2) (rayT i) (by omega)]
    · split
      · rename_i he
        have e := ray_mono (s:=rayS i+2) (t:=rayT i) (a:=3) (b:=0) ν (by omega) (by omega)
        norm_num [rayY]
        linarith only [e,h3]
      · norm_num [rayY]
        linarith only [m,hM]

private theorem ray_floor (a b : ℤ) :
    decodeZ rayY ((a^2-b^2)/rayY) ≤ (decodeZ rayY a)^2 - (decodeZ rayY b)^2 := by
  have h : (↑((a^2-b^2)/rayY):ℝ) * rayY ≤ (a:ℝ)^2-(b:ℝ)^2 := by
    exact_mod_cast Int.ediv_mul_le (a^(2:ℕ)-b^(2:ℕ)) (show rayY ≠ 0 by decide)
  unfold decodeZ
  rw [div_pow,div_pow,← sub_div]
  have hY : (0:ℝ)<rayY := by norm_num [rayY]
  rw [sq (rayY:ℝ),← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hY).mpr h) hY.le

theorem ray_initial_box {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hκ : 0.74 ≤ physicalKappa rate ν) (hM : mixed ν 2 0 ≤ 0.393)
    {q : RayBand} (h0 : 0 ≤ q.1.1) (hl : (q.1.1:ℝ) / 100000 ≤ mixed ν 2 0)
    (hu : mixed ν 2 0 ≤ (q.1.2:ℝ) / 100000) (i : RayIndex) :
    rayX ν i ∈ Set.Icc (decodeZ rayY (rayLo q i)) (decodeZ rayY (rayHi q i)) := by
  obtain ⟨hp,hd,hn⟩ := ray_prior_box i
  constructor
  · unfold rayLo
    split
    · rename_i he
      have hs : rayS i=0 := by simp [rayS,he]
      have ht : rayT i=0 := by simp [rayT,he]
      apply (ray_floor _ _).trans
      change _ ≤ (mixed ν (rayS i+2) (rayT i))^2 - rayOld i ^ 2
      rw [hs,ht]
      refine sub_le_sub ?_ (pow_le_pow_left₀ (hp.le.trans hd) hn 2)
      rw [show decodeZ rayY (q.1.1*10000000) = (q.1.1:ℝ)/100000 by
        norm_num [decodeZ,rayY]; ring]
      exact pow_le_pow_left₀ (by positivity) hl 2
    · rw [show decodeZ rayY 0 = 0 by simp [decodeZ]]
      exact jointDefect_nonneg hc _ _
  · have hm := ray_cap hc hκ hM hu i
    have hnn := (gramOldMoment_nonneg prior _).trans
      (calibrated_gram_moment hc (rayS i+2) (rayT i))
    have hm' := pow_le_pow_left₀ hnn hm 2
    have hd' := pow_le_pow_left₀ hp.le hd 2
    have hf := neg_le_neg (ray_floor (rayD i) (rayCap q i))
    rw [neg_sub] at hf
    unfold rayHi
    rw [show ∀ z : ℤ, decodeZ rayY (-z) = - decodeZ rayY z from
      fun z => by simp [decodeZ,neg_div]]
    exact (sub_le_sub hm' hd').trans hf

#print axioms ray_prior_bound
#print axioms ray_initial_box
def rayErr : ℝ := (640018/100000)*(132289363/1000000000)*(81/10000000) + 1/10^15
def rayTheta (q : RayBand) := (q.2:ℝ) / 10000
def rayBill (q : RayBand) := rayErr + rayTheta q * 0.04739
def rayR : ℝ := 1 - (373913589/1000000000)

private theorem ray_sum (f : ℕ → ℕ → ℝ) :
    (∑ i : RayIndex, f (rayS i) (rayT i)) = ∑ s∈range 96,∑ t∈range 26, f s t := by
  let e : RayIndex ≃ Fin 96 × Fin 26 := (finProdFinEquiv (m:=96) (n:=26)).symm
  change (∑ i : RayIndex, f (e i).1.val (e i).2.val) = _
  rw [Equiv.sum_comp e (fun p => f p.1.val p.2.val), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun s => ∑ t∈range 26, f s t) 96

theorem ray_gram {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hκ : 0.74 ≤ physicalKappa rate ν) (hM : mixed ν 2 0 ≤ 0.393) :
    (∑ i : RayIndex, rayBeta i * rayX ν i) ≤ 0.04739 := by
  rw [show (∑ i : RayIndex, rayBeta i * rayX ν i) =
    ∑ s∈range 96, ∑ t∈range 26, roundedBeta s t * jointDefect prior ν s t from
    ray_sum (fun s t => roundedBeta s t * jointDefect prior ν s t)]
  exact (selected_middle_padded_inputs hc hκ hM).2.2

theorem ray_price (q : RayBand) :
    (fun i => rayTheta q * rayBeta i) =
    (fun i => decodeZ (rayY*rayY) (rayPrice q i)) := by
  funext i
  norm_num [rayTheta,rayBeta,roundedBeta,decodeZ,rayY,rayPrice]
  ring

def RayWindowNegative (A : RayIndex → RayIndex → ℤ) (q : RayBand) : Prop :=
  ∀ x : RayIndex → ℝ,
    (∀ i, x i ∈ Set.Icc (decodeZ rayY (rayLo q i)) (decodeZ rayY (rayHi q i))) →
    score (fun i j => decodeZ rayY (A i j)) (fun i => decodeZ (rayY*rayY) (rayPrice q i))
      rayWeight (fun i => decodeZ rayY (rayN i)) rayR (rayBill q) x < 0

private theorem with_ray_cover {x : ℝ} {P : Prop} (hl : 0.315 ≤ x) (hu : x ≤ 0.393)
    (h : ∀ q ∈ rayBands, 0 ≤ q.1.1 → (q.1.1 : ℝ) / 100000 ≤ x →
      x ≤ (q.1.2 : ℝ) / 100000 → P) : P := by
  obtain ⟨q,hq,h0,h₁,h₂⟩ := ray_cover (x := x) hl hu
  exact h q hq h0 h₁ h₂

section
attribute [local irreducible] score

set_option maxRecDepth 4096 in
theorem ray_middle_negative {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hκ : 0.74 ≤ physicalKappa rate ν) (hl : 0.315 ≤ mixed ν 2 0)
    (hu : mixed ν 2 0 ≤ 0.393)
    {A : RayIndex → RayIndex → ℤ} (hcheck : ∀ q ∈ rayBands, RayWindowNegative A q)
    {K : RayIndex → RayIndex → ℝ} (hK : ∀ i j, K i j ≤ decodeZ rayY (A i j))
    {c : ℝ} (he : c ≤ rayErr) :
    score K (fun _ => 0) rayWeight rayOld rayR c (rayX ν) < 0 := by
  let answer := score K (fun _ => 0) rayWeight rayOld rayR c (rayX ν) < 0
  change answer
  have hfinish (q : RayBand) (hq : q ∈ rayBands) (h0 : 0 ≤ q.1.1)
      (h₁ : (q.1.1 : ℝ) / 100000 ≤ mixed ν 2 0)
      (h₂ : mixed ν 2 0 ≤ (q.1.2 : ℝ) / 100000) :
      answer := by
    have hw : ∀ i, 0 ≤ rayWeight i := by
      intro i
      unfold rayWeight rayV
      positivity
    have h := score_outward K (fun i j => decodeZ rayY (A i j)) (fun _ => 0)
      rayWeight rayOld (fun i => decodeZ rayY (rayN i)) (rayX ν) rayR c rayErr hK
      (by norm_num [rayR]) he (fun i => (ray_prior_bound i).1)
      (fun i => (ray_prior_bound i).2) hw (fun i => jointDefect_nonneg hc _ _)
    have hθ : 0 ≤ rayTheta q := by unfold rayTheta; positivity
    have ht := score_pay_gram (fun i j => decodeZ rayY (A i j)) rayBeta rayWeight
      (fun i => decodeZ rayY (rayN i)) (rayX ν) rayR rayErr (rayTheta q) 0.04739 hθ
      (ray_gram hc hκ hu)
    rw [ray_price] at ht
    have hneg : RayWindowNegative A q := by
      exact @hcheck q hq
    have hinside : ∀ i, rayX ν i ∈ Set.Icc (decodeZ rayY (rayLo q i)) (decodeZ rayY (rayHi q i)) :=
      ray_initial_box hc hκ hu (q := q) h0 h₁ h₂
    show score K (fun _ => 0) rayWeight rayOld rayR c (rayX ν) < 0
    calc
      _ ≤ score (fun i j => decodeZ rayY (A i j)) (fun _ => 0) rayWeight
          (fun i => decodeZ rayY (rayN i)) rayR rayErr (rayX ν) := h
      _ ≤ score (fun i j => decodeZ rayY (A i j)) (fun i => decodeZ (rayY*rayY) (rayPrice q i))
          rayWeight (fun i => decodeZ rayY (rayN i)) rayR (rayBill q) (rayX ν) := ht
      _ < 0 := hneg (rayX ν) hinside
  exact @with_ray_cover (mixed ν 2 0) answer hl hu hfinish

end

#print axioms ray_gram
#print axioms ray_middle_negative

end Response.SATSign.Middle.NorthFinite

