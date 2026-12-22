module

public import SATDotPriorChord
@[expose] public section

/-! Exact selected-prior polynomial means for the seven mixed rows.
Only degrees 400, 600 and 1000 need interpolation beyond the fixed box. -/
noncomputable section
namespace Response.SATSign.DotMoment.MixedPrior
open MeasureTheory Finset
open Response.ER (Law UnitInterval)
open Response.SATModel (moment moment_mem)
open Response.SATModel.Field (Row endpoints)

def orbitBound (j : ℕ) : ℤ×ℤ :=
  if j=0 then (10^10,10^10)
  else if j=400 then (4053588,4597071)
  else if j=600 then (2136767,2491697)
  else if j=1000 then (1107480,1139809)
  else match orbitRows.find? (fun r : Row => decide (r.1=j)) with
    | some r => r.2
    | none => (0,10^10)

theorem orbit_bound_sound_on_box {P : Law} (hp : P ∈ Response.SATModel.Field.Box)
    (j : ℕ) :
    ((orbitBound j).1:ℝ) ≤ 10^10*moment P j ∧
      10^10*moment P j ≤ ((orbitBound j).2:ℝ) := by
  by_cases h₀ : j=0
  · subst j
    norm_num [orbitBound, moment]
  by_cases h400 : j=400
  · subst j
    norm_num [orbitBound]
    have h₁ := endpoints hp (r:=(390,4743313,4757268)) (by decide +kernel)
    have h₂ := endpoints hp (r:=(433,4053588,4068418)) (by decide +kernel)
    have hl := moment_antitone P (by decide : 400≤433)
    have hc := curve_moment_chord P (a:=390) (b:=43) (i:=10) (by decide) (by decide) (by decide)
    norm_num at h₁ h₂ hc
    constructor <;> linarith only [h₁.2,h₂.1,h₂.2,hl,hc]
  by_cases h600 : j=600
  · subst j
    norm_num [orbitBound]
    have h₁ := endpoints hp (r:=(593,2513369,2531497)) (by decide +kernel)
    have h₂ := endpoints hp (r:=(659,2136767,2156236)) (by decide +kernel)
    have hl := moment_antitone P (by decide : 600≤659)
    have hc := curve_moment_chord P (a:=593) (b:=66) (i:=7) (by decide) (by decide) (by decide)
    norm_num at h₁ h₂ hc
    constructor <;> linarith only [h₁.2,h₂.1,h₂.2,hl,hc]
  by_cases h1000 : j=1000
  · subst j
    norm_num [orbitBound]
    have h₁ := endpoints hp (r:=(903,1307705,1332050)) (by decide +kernel)
    have h₂ := endpoints hp (r:=(1003,1107480,1133863)) (by decide +kernel)
    have hl := moment_antitone P (by decide : 1000≤1003)
    have hc := curve_moment_chord P (a:=903) (b:=100) (i:=97) (by decide) (by decide) (by decide)
    norm_num at h₁ h₂ hc
    constructor <;> linarith only [h₁.2,h₂.1,h₂.2,hl,hc]
  simp only [orbitBound,h₀,h400,h600,h1000,ite_false]
  cases h : orbitRows.find? (fun r : Row => decide (r.1=j)) with
  | none =>
    obtain ⟨hL,hH⟩ := moment_mem P j
    norm_num
    constructor <;> linarith only [hL,hH]
  | some r =>
    have hM := List.mem_of_find?_eq_some h
    have hj : r.1=j := of_decide_eq_true (List.find?_some (p:=fun z : Row => decide (z.1=j)) h)
    rw [← hj]
    norm_num
    exact endpoints hp hM

def terms : Array (Array (ℕ×ℤ)) :=
  #[#[(0,618496353),(1,-44909033651),(2,-67039576248),(3,-38117392659),(5,-42682273760),(6,-6676324213),(12,-40848677175),(15,-4735829617),(19,28292565686),(33,-121192447692),(50,348954379720),(63,-28929611557),(78,-1274687957170),(97,1361620504238),(149,-510722776616),(255,189592687837),(400,-88549033336),(600,22228004246),(1593,-2685443906)],
  #[(1,30237370608),(2,-898453187770),(3,7091624847975),(4,-13357720849026),(5,10334451393703),(8,-4521508308690),(12,4708812369489),(15,-3383063141509),(23,1029691948381),(33,-458094341474),(50,150189645719),(78,-66009605371),(120,60392068542),(185,-138027880550),(255,124911128585),(400,-43792964096),(1000,8807151440),(1593,-4389708493)],
  #[(1,59342733450),(2,-1197925036497),(3,6060864670956),(4,-7117028012309),(6,4423758540860),(10,-3826199531079),(15,5704698160191),(19,-5120943351234),(28,2397515881113),(40,-1259447314707),(63,550278728149),(97,-265693630092),(185,22587671616),(255,44500560722),(400,-47610139848),(600,14762112300),(1593,-2599251486)],
  #[(0,307498013),(1,-29900928907),(2,798134301071),(3,-9017078429560),(4,34050652786978),(5,-42273190862584),(7,26895551392793),(10,-14700908368429),(15,6951992142314),(23,-3921332583190),(33,2299839210624),(50,-1132796940353),(78,607345238332),(120,-333971079584),(255,110985650481),(400,-62988531290),(600,5124212189),(1000,8691188855),(1593,-6083048199)],
  #[(0,744990018),(1,-48235484542),(2,882087158472),(3,-7149122941130),(4,16937780367539),(6,-26765637043384),(8,25413228912506),(12,-14075127050312),(19,9555661642041),(28,-8174059864546),(40,5764718048626),(63,-5161924682842),(78,3665344504038),(120,-761831158275),(185,50803633320),(255,45237945163),(600,-14301395129),(1593,510882555)],
  #[(1,-315412492),(2,65420112189),(3,-1445463984075),(4,8027315772525),(5,-9444062807167),(7,5881822270861),(10,-3355522370509),(15,1776022921916),(23,-1203016566025),(33,884229384404),(50,-752360780779),(63,493337437351),(97,-116134522428),(185,46488797011),(255,-29552691990),(400,-3782728714),(600,5114434284),(1593,-1225937370)],
  #[(0,426544022),(1,-27519452475),(2,525304271191),(3,-3970184305392),(4,9417282583340),(6,-12511836493726),(8,10983039725514),(12,-5613542479565),(19,3579554162192),(28,-2958646011097),(40,2045328888198),(63,-1831313457129),(78,1329009181827),(120,-333498150571),(185,98152971278),(400,-37877731554),(600,15578950912),(1593,-1849078746)]]
def term (r : Fin 7) (j : Fin 19) : ℕ×ℤ := (terms[r.val]!)[j.val]?.getD (0,0)
def poly (r : Fin 7) (x : UnitInterval) : ℝ :=
  ∑ j : Fin 19, ((term r j).2:ℝ)/10^12 * x.val^(term r j).1
def signedTermPrice (kv : ℕ×ℤ) : ℤ :=
  let (k,v) := kv
  v*(if 0≤v then (orbitBound k).2 else (orbitBound k).1)
def priceTerm (r : Fin 7) (j : Fin 19) : ℤ := signedTermPrice (term r j)
def price (r : Fin 7) : ℤ := ∑ j : Fin 19, priceTerm r j

theorem poly_cont (r : Fin 7) : Continuous (poly r) := by
  unfold poly
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_subtypeVal.pow _)

theorem signed_poly_mean_on_box {P : Law} {I : Type} [Fintype I]
    (hp : P ∈ Response.SATModel.Field.Box) (kv : I→ℕ×ℤ) :
    (∫ x : UnitInterval, ∑ j, (((kv j).2:ℝ)/10^12)*x.val^(kv j).1 ∂P.toMeasure)
      ≤ ((∑ j,signedTermPrice (kv j):ℤ):ℝ)/10^22 := by
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    push_cast
    rw [sum_div]
    apply sum_le_sum
    intro j hj
    let k := (kv j).1
    let a := (kv j).2
    change (a:ℝ)/10^12 * moment P k ≤ (signedTermPrice (kv j):ℝ)/10^22
    obtain ⟨hL,hU⟩ := orbit_bound_sound_on_box hp k
    have he : signedTermPrice (kv j) = a*(if 0≤a then (orbitBound k).2 else (orbitBound k).1) := rfl
    rw [he,Int.cast_mul]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^22)).mpr
    by_cases h : 0≤a
    · simp only [h, ite_true]
      have hA : 0≤(a:ℝ) := by exact_mod_cast h
      nlinarith only [mul_le_mul_of_nonneg_left hU hA]
    · simp only [h, ite_false]
      have hA : (a:ℝ)≤0 := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
      nlinarith only [mul_le_mul_of_nonpos_left hL hA]
  · intro j _
    exact (Response.SAT.compact_int (continuous_const.mul (continuous_subtypeVal.pow _)))

theorem poly_mean_on_box {P : Law} (hp : P ∈ Response.SATModel.Field.Box)
    (r : Fin 7) : (∫ x, poly r x ∂P.toMeasure) ≤ (price r:ℝ)/10^22 :=
  signed_poly_mean_on_box hp (term r)

theorem m30_price_int : price (0 : Fin 7) = -520808257412762835355 := by
  decide +kernel

theorem m30_poly_mean_on_box {P : Law} (hp : P ∈ Response.SATModel.Field.Box) :
    (∫ x, poly (0 : Fin 7) x ∂P.toMeasure) ≤ ((-520808257412762835355 : ℤ) : ℝ)/10^22 := by
  simpa only [m30_price_int] using poly_mean_on_box hp (0 : Fin 7)

#print axioms signed_poly_mean_on_box
#print axioms m30_poly_mean_on_box
end Response.SATSign.DotMoment.MixedPrior
