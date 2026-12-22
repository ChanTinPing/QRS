module

public import SATDotPureKappaTrials
public import SATDotMixedDual
public import SATDotMixedPriorPriceCore
@[expose] public section

/-! The three requested pure-moment bounds on the actual calibrated law.
The final pointwise price on each covering strip is the only remaining input. -/
noncomputable section
namespace Response.SATSign.DotMoment.PurePrice
open Set Finset MeasureTheory
open Response.ER (UnitInterval)
open Response.SAT
open PureTrial (cross cross_bound cross_integrable budget)
open MixedPrior (signedTermPrice signed_poly_mean_on_box)

def powers (r : Fin 3) : ℕ := ![5,10,20] r
def massUnits (r : Fin 3) : ℤ := ![0,2814285638,9065078878] r
def gramUnits (r : Fin 3) : ℤ := ![28539207085,37670008212,47720657510] r
def epsUnits (r : Fin 3) : ℤ := ![305684,575444,861523] r
def baseUnits (r : Fin 3) : ℤ := ![0,383,383] r
def capUnits (r : Fin 3) : ℤ := ![3610,3240,2990] r
def massPrice (r : Fin 3) : ℝ := (massUnits r:ℝ)/10^10
def gramPrice (r : Fin 3) : ℝ := (gramUnits r:ℝ)/10^10
def epsPrice (r : Fin 3) : ℝ := (epsUnits r:ℝ)/10^9
def base (r : Fin 3) : ℝ := (baseUnits r:ℝ)/1000
def cap (r : Fin 3) : ℝ := (capUnits r:ℝ)/10^4

theorem massUnits_nn (r : Fin 3) : 0 ≤ massUnits r := by revert r; decide +kernel
theorem gramUnits_nn (r : Fin 3) : 0 ≤ gramUnits r := by revert r; decide +kernel
theorem mass_nn (r : Fin 3) : 0 ≤ massPrice r :=
  div_nonneg (by exact_mod_cast massUnits_nn r) (by norm_num)
theorem gram_nn (r : Fin 3) : 0 ≤ gramPrice r :=
  div_nonneg (by exact_mod_cast gramUnits_nn r) (by norm_num)

def terms : Array (Array (ℕ×ℤ)) :=
#[
  #[(0,3370166),(1,181004188601),(2,-229842060476),(3,-151128443125),(4,19950404702),(6,-365949857089),(8,404353205015),(12,-417489196508),(19,81115638904),(33,346991841887),(50,-1287324155104),(78,1346254890703),(120,-1068066947792),(185,633009328810),(255,-274959167866),(600,27291372362),(1000,-18645956391),(1593,830774318)],
  #[(1,158340130153),(2,-382311315315),(3,384501081317),(4,-2363937949861),(5,3132905074382),(8,-3699271779595),(12,5756880285834),(15,-4970124744064),(23,1610988487527),(40,-1096577882722),(63,1160500594143),(97,-1231681536714),(185,1027228334041),(255,-815497090223),(400,196644073103),(1000,-42190571305),(1593,12313905342)],
  #[(0,74591841),(1,434717788428),(2,-280903910085),(3,-1567006600984),(4,5099796005221),(5,-7546300255370),(8,11401352882394),(12,-27504391444166),(15,26501843265464),(23,-11052038264738),(40,10159082614520),(50,-8576841692340),(78,2624853291403),(120,-1087570012397),(185,445638333401),(255,-357740369252),(600,137020951332),(1000,-127507585684),(1593,38620132640)]]

def term (r : Fin 3) (j : Fin 19) : ℕ×ℤ := (terms[r.val]!)[j.val]?.getD (0,0)

def poly (r : Fin 3) (x : UnitInterval) : ℝ :=
  ∑ j, ((term r j).2:ℝ)/10^12*x.val^(term r j).1

theorem poly_cont (r : Fin 3) : Continuous (poly r) := by
  unfold poly
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_subtypeVal.pow _)

def budgetPoly (r : Fin 3) : ℤ := ∑ j, signedTermPrice (term r j)

theorem price_integral (r : Fin 3) {P : Response.ER.Law} (hp : P ∈ SATModel.Field.Box) :
    (∫ x, poly r x ∂P.toMeasure) ≤ (budgetPoly r:ℝ)/10^22 :=
  signed_poly_mean_on_box hp (term r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem exact_scalar (r : Fin 3) :
    (budgetPoly r:ℚ)/10^22+(epsUnits r:ℚ)/10^9+
        ((gramUnits r:ℚ)/10^10)*(1272821/10^7+(budget r:ℚ)/10^18-74000/1280036)-
        ((massUnits r:ℚ)/10^10)*((baseUnits r:ℚ)/1000) < (capUnits r:ℚ)/10^4 := by
  fin_cases r <;> decide +kernel

theorem scalar_sound (r : Fin 3) :
    (budgetPoly r:ℝ)/10^22+epsPrice r+gramPrice r*(0.1272821+(budget r:ℝ)/10^18-0.74/12.80036)-
      massPrice r*base r < cap r := by
  have h := Rat.cast_lt (K:=ℝ).mpr (exact_scalar r)
  push_cast at h
  unfold epsPrice gramPrice massPrice base cap
  norm_num at h ⊢
  exact h

def Rows (r : Fin 3) (l : UnitInterval → ℝ) : Prop :=
  ∀ u : Input, u.2.val^(powers r)+massPrice r*u.2.val^2-2*gramPrice r*cross r u ≤
    poly r u.1+(u.2.val-u.1.val)*l u.1+epsPrice r

theorem cap_on_box (r : Fin 3) {P : Response.ER.Law} {ν : ChannelLaw} {l : UnitInterval → ℝ} {rate L : ℝ}
    (hpP : P ∈ SATModel.Field.Box) (regular : Regular P) (rate_pos : 0 < rate) (hR : 2*rate ≤ 12.80036)
    (hcal : Calibrated P ν) (hκ : 0.74≤physicalKappa rate ν)
    (hM : base r ≤ mixed ν 2 0) (hl : Measurable l) (hL : ∀ x, |l x|≤L)
    (hbox : Rows r l) : mixed ν (powers r) 0 < cap r := by
  have hb := gram_nn r
  have hp : 0≤massPrice r*(mixed ν 2 0-base r) :=
    mul_nonneg (mass_nn r) (sub_nonneg.mpr hM)
  have hK := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤0.74)
    (mul_pos (by norm_num : (0:ℝ)<2) rate_pos) hR
  have ha := actual_mixed_of_dual (s:=powers r) (t:=0) regular rate_pos hcal hb hκ hp
    (scalar_price_chord hpP) (cross_bound r regular hcal) (cross_integrable r ν) (poly_cont r) hl hL
    (by intro u; simpa only [pow_zero,mul_one] using hbox u)
  linarith only [ha, price_integral r hpP, scalar_sound r, mul_le_mul_of_nonneg_left hK hb]

#print axioms exact_scalar
#print axioms cap_on_box
end Response.SATSign.DotMoment.PurePrice
