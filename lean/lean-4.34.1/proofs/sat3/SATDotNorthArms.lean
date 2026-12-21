module

public import SATDotNorthCalc
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-! Ordered two-arm law for the *middle* kernel. The two coordinates
are independent draws from the literal 62-atom substitute, not the
separate 84-point high-band rule. We keep the integer factors visible
for exact moment arithmetic. -/
namespace Response.SATSign.Middle.NorthFinite.Arms
open Finset

abbrev Idx := Fin 62 × Fin 62
def scale : ℕ := 10^22
def rows : List (ℕ × ℕ) := [
  (10000000000000000000000,48249205082877470698),
  (9277434863285528690688,158825582877525999616),
  (8500160902253981466624,194457012257241169920),
  (7595721232249684754432,320715353228035555328),
  (6703200460356393631744,559367250830963900416),
  (5419941884591870050304,935798465349539332096),
  (4723665527410146672640,214185105909818163200),
  (4065696597405990912000,1088628469862545358848),
  (3127034442588536963072,1146978258187347034112),
  (2375208190954581262336,1070948756635172864000),
  (1891906579819820744704,498747265796696244224),
  (1604135677751728275456,818570116378082148352),
  (1153251210380626100224,921835572862737711104),
  (784730519807207931904,682095729323641798656),
  (629760993480151531520,109472352968121860096),
  (505395035491347660800,414189331484082962432),
  (383883980175521415168,174610849843416891392),
  (291587569893972672512,242100483198036639744),
  (198410947443703382016,140189691865911246848),
  (159228515045117394944,56836775279713812480),
  (120945541250778726400,68891752077622050816),
  (91866861562447036416,43860550885717843968),
  (66045267093148344320,35461473035836227584),
  (47481509994114940928,20346027185686417408),
  (40259273384597544960,1261581163215443968),
  (32308823683450032128,15500797935085862912),
  (20808059174495408128,8651604212286241792),
  (14158857103468107776,3493486172886475264),
  (10754673152520206336,1813440719173624320),
  (8630827370839856128,1326911730851555840),
  (6204906636050643968,998120887144507904),
  (4979554215032769536,549287845008839872),
  (3388340833634285056,522679216467901056),
  (2435958642256205312,176358575339578848),
  (1751268481576599552,166668169114997728),
  (1330214718888103936,49504466359607160),
  (956322931969135872,67180423048908928),
  (650730547475436288,26438097518773672),
  (442790015027420352,18593333139860916),
  (318332250729891776,4610263181863481),
  (228856610166521760,6616122102335978),
  (155725625987435040,1265837140127821),
  (118284844371813552,1862006100724424),
  (85037781924198544,585681152021185),
  (55873804177420288,615954682167009),
  (38209938462825752,101545862611433),
  (28734418380711352,80043715491351),
  (23762189738479260,107760874875503),
  (12220265142842004,52157369292047),
  (5715007736466630,13179760384662),
  (2672717248447324,3114124396127),
  (1249940125989109,759912473965),
  (642811118014488,86908022392),
  (483403123581872,98274413839),
  (226071411610963,26412680276),
  (140590432574810,4155413159),
  (87431089100227,4039328241),
  (44963494622806,575895841),
  (27962125392369,572198749),
  (7395346343896,68246630),
  (1617450153539,1332953),
  (756427134172,819416)]
def raw (i : Fin 62) := rows[i.val]'(i.isLt)
def den (i : Idx) := scale * ((raw i.1).1 + (raw i.2).1) - (raw i.1).1 * (raw i.2).1
def un (i : Idx) := (scale - (raw i.1).1) * (raw i.2).1
def vn (i : Idx) := (scale - (raw i.2).1) * (raw i.1).1
def wt (i : Idx) := (raw i.1).2 * (raw i.2).2

noncomputable section
def u (i : Idx) : ℝ := (un i : ℝ) / den i
def v (i : Idx) : ℝ := (vn i : ℝ) / den i
def w (i : Idx) : ℝ := (wt i : ℝ) / (scale:ℝ)^2

theorem scale_pos : 0 < scale := by decide

set_option maxRecDepth 10000 in
theorem admissible : ∀ i, 0 < (raw i).1 ∧ (raw i).1 ≤ scale ∧ 0 < (raw i).2 := by
  decide +kernel

theorem mass : ∑ i, (raw i).2 = scale := by
  rw [← List.sum_ofFn]
  decide +kernel

theorem wt_mass : ∑ i, wt i = scale^2 := by
  rw [Fintype.sum_prod_type]
  unfold wt
  simp only [← mul_sum,← sum_mul,mass,pow_two]

theorem w_mass : ∑ i, w i = 1 := by
  unfold w
  simp only [div_eq_mul_inv]
  rw [←sum_mul,←div_eq_mul_inv,← Nat.cast_sum,wt_mass,Nat.cast_pow]
  exact div_self (by have := scale_pos; positivity)

theorem w_nonneg (i : Idx) : 0 ≤ w i := by unfold w; positivity

theorem vn_lt (i : Idx) : vn i < den i := by
  obtain ⟨hb,hb',_⟩ := admissible i.2
  unfold vn den
  rw [Nat.sub_mul, mul_comm (raw i.2).1 (raw i.1).1,mul_add]
  have hh := Nat.mul_le_mul_left (raw i.1).1 hb'
  rw [mul_comm (raw i.1).1 scale] at hh
  have hp := Nat.mul_pos scale_pos hb
  omega

theorem un_lt (i : Idx) : un i < den i := by
  have h := vn_lt i.swap
  simpa only [vn,un,den,Prod.fst_swap,Prod.snd_swap,
    add_comm (raw i.2).1 (raw i.1).1,mul_comm (raw i.2).1 (raw i.1).1] using h

theorem den_pos (i : Idx) : 0 < den i := lt_of_le_of_lt (Nat.zero_le _) (vn_lt i)
theorem v_mem (i : Idx) : 0 ≤ v i ∧ v i < 1 := by
  unfold v
  have h : (0:ℝ) < den i := by exact_mod_cast den_pos i
  exact ⟨by positivity, (div_lt_one h).mpr (by exact_mod_cast vn_lt i)⟩

theorem u_mem (i : Idx) : 0 ≤ u i ∧ u i < 1 := by
  unfold u
  have h : (0:ℝ) < den i := by exact_mod_cast den_pos i
  exact ⟨by positivity, (div_lt_one h).mpr (by exact_mod_cast un_lt i)⟩

#print axioms w_mass
#print axioms v_mem
#print axioms u_mem
end
end Response.SATSign.Middle.NorthFinite.Arms
