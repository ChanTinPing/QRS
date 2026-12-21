module

public import SATTaggedRoots
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

/-!
# Exact curvature polynomial: univariate certificates
Each displayed Bernstein identity is rational, with no imported solver or
trust in polynomial arithmetic outside the Lean kernel.
-/
noncomputable section
namespace Response.SATSign.Tagged
open Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def bound (x : ℝ) := (10010-131806*x+835574*x^2-2834986*x^3+
  5401862*x^4-5804205*x^5+3287260*x^6-763700*x^7)/10000

def decrease (x : ℝ) := (131806-1671148*x+8504958*x^2-
  21607448*x^3+29021025*x^4-19723560*x^5+5345900*x^6)/10000

def excess (x : ℝ) := bound x-x*(1-x)*(1-2*x)
def gapD (x : ℝ) := discr x (bound x)

private theorem gapD_0 (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1/6) : 0 ≤ gapD x := by
  let a := 6*x-0
  let b := 1-6*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show gapD x = (342764853755904000*b^21 +
      1545011640511522898971852800*a^1*b^20 +
      24670491915783085752039505920*a^2*b^19 +
      185752447342465201130039279616*a^3*b^18 +
      877189362345256319629484507136*a^4*b^17 +
      2914163329404393464760773038080*a^5*b^16 +
      7238865546225719181266250571776*a^6*b^15 +
      13945939074915145195311796276224*a^7*b^14 +
      21325726788664679462157467618304*a^8*b^13 +
      26267955223819438713006841690368*a^9*b^12 +
      26291480966192487636509261269824*a^10*b^11 +
      21470512610680105401483954770016*a^11*b^10 +
      14305815102833442622403959679280*a^12*b^9 +
      7746647484352193893493006114088*a^13*b^8 +
      3381328605072390776965312317900*a^14*b^7 +
      1174065649421443563461179302711*a^15*b^6 +
      317971816331861434713096690036*a^16*b^5 +
      65279143599568851245669636076*a^17*b^4 +
      9743693047488418477907484000*a^18*b^3 +
      992639355673952942055661968*a^19*b^2 +
      62119117715564071104374592*a^20*b^1 +
      1877216220547399354597696*a^21) / 342764853755904000000000000 by
    unfold a b gapD discr bound
    ring]
  positivity

private theorem gapD_1 (x : ℝ) (hl : 1/6 ≤ x) (hr : x ≤ 1/3) : 0 ≤ gapD x := by
  let a := 6*x-1
  let b := 2-6*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show gapD x = (1877216220547399354597696*b^21 +
      16723963547426701788728640*a^1*b^20 +
      84736272311205555742742928*a^2*b^19 +
      739653590917428413802466304*a^3*b^18 +
      6707384884644232131452088108*a^4*b^17 +
      40228332765932756899336441572*a^5*b^16 +
      163858781925612121144006770231*a^6*b^15 +
      483650005849550555399238538278*a^7*b^14 +
      1082887169679076497844567708692*a^8*b^13 +
      1894698499173950130783060909016*a^9*b^12 +
      2640340652623684544521694187600*a^10*b^11 +
      2964647668507711447164199009248*a^11*b^10 +
      2698173226691063969669429050304*a^12*b^9 +
      1992880598204762242023512234880*a^13*b^8 +
      1190609609024963711728079320320*a^14*b^7 +
      570624748297474134890917280256*a^15*b^6 +
      216265466487216768564307553280*a^16*b^5 +
      63348522837707581329764911104*a^17*b^4 +
      13829845846172747114110676992*a^18*b^3 +
      2117690291114103964414451712*a^19*b^2 +
      202831881878106621035692032*a^20*b^1 +
      9139050169685057747714048*a^21) / 342764853755904000000000000 by
    unfold a b gapD discr bound
    ring]
  positivity

theorem gapD_nn (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1/3) : 0 ≤ gapD x := by
  rcases le_total x (1/6) with h|h
  · exact gapD_0 x hl h
  have ll := h
  exact gapD_1 x ll hr

private theorem excess_0 (x : ℝ) (hl : 1/3 ≤ x) (hr : x ≤ 1/2) : 0 ≤ excess x := by
  let a := 6*x-2
  let b := 3-6*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show excess x = (9805472*b^7 +
      61717392*a^1*b^6 +
      173870064*a^2*b^5 +
      287880480*a^3*b^4 +
      315694098*a^4*b^3 +
      229549221*a^5*b^2 +
      98111736*a^6*b^1 +
      18143352*a^7) / 699840000 by
    unfold a b excess bound
    ring]
  positivity

theorem excess_nn (x : ℝ) (hl : 1/3 ≤ x) (hr : x ≤ 1/2) : 0 ≤ excess x := by
  exact excess_0 x hl hr

private theorem decrease_0 (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1/4) : 0 ≤ decrease x := by
  let a := 4*x-0
  let b := 1-4*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (134969344*b^6 +
      382002176*a^1*b^5 +
      429788032*a^2*b^4 +
      252798080*a^3*b^3 +
      91231748*a^4*b^2 +
      23303008*a^5*b^1 +
      3450615*a^6) / 10240000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_1 (x : ℝ) (hl : 1/4 ≤ x) (hr : x ≤ 1/2) : 0 ≤ decrease x := by
  let a := 4*x-1
  let b := 2-4*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (3450615*b^6 +
      18104372*a^1*b^5 +
      65238568*a^2*b^4 +
      97033984*a^3*b^3 +
      66468464*a^4*b^2 +
      21266368*a^5*b^1 +
      2583552*a^6) / 10240000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_2 (x : ℝ) (hl : 1/2 ≤ x) (hr : x ≤ 5/8) : 0 ≤ decrease x := by
  let a := 8*x-4
  let b := 5-8*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (165347328*b^6 +
      807602176*a^1*b^5 +
      1540039424*a^2*b^4 +
      1453860352*a^3*b^3 +
      713304352*a^4*b^2 +
      171886712*a^5*b^1 +
      15994611*a^6) / 655360000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_3 (x : ℝ) (hl : 5/8 ≤ x) (hr : x ≤ 21/32) : 0 ≤ decrease x := by
  let a := 32*x-20
  let b := 21-32*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (65513926656*b^6 +
      315342456832*a^1*b^5 +
      618013613312*a^2*b^4 +
      628932876032*a^3*b^3 +
      349102001104*a^4*b^2 +
      99833691656*a^5*b^1 +
      11480819923*a^6) / 2684354560000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_4 (x : ℝ) (hl : 21/32 ≤ x) (hr : x ≤ 43/64) : 0 ≤ decrease x := by
  let a := 64*x-42
  let b := 43-64*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (734772475072*b^6 +
      3418274142656*a^1*b^5 +
      6424117053904*a^2*b^4 +
      6199213172768*a^3*b^3 +
      3212900991860*a^4*b^2 +
      841916032924*a^5*b^1 +
      87614163987*a^6) / 171798691840000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_5 (x : ℝ) (hl : 43/64 ≤ x) (hr : x ≤ 87/128) : 0 ≤ decrease x := by
  let a := 128*x-86
  let b := 87-128*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (5607306495168*b^6 +
      23524445402944*a^1*b^5 +
      38593162179920*a^2*b^4 +
      31158434554976*a^3*b^3 +
      13046929656628*a^4*b^2 +
      3012874791476*a^5*b^1 +
      448357754155*a^6) / 10995116277760000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_6 (x : ℝ) (hl : 87/128 ≤ x) (hr : x ≤ 11/16) : 0 ≤ decrease x := by
  let a := 128*x-87
  let b := 88-128*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (448357754155*b^6 +
      2367418258384*a^1*b^5 +
      9819646991168*a^2*b^4 +
      24439251703808*a^3*b^3 +
      31344744288256*a^4*b^2 +
      19503443148800*a^5*b^1 +
      4697365413888*a^6) / 10995116277760000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_7 (x : ℝ) (hl : 11/16 ≤ x) (hr : x ≤ 3/4) : 0 ≤ decrease x := by
  let a := 16*x-11
  let b := 12-16*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (17919027*b^6 +
      372429608*a^1*b^5 +
      2640240016*a^2*b^4 +
      6907158272*a^3*b^3 +
      8279409920*a^4*b^2 +
      4652984320*a^5*b^1 +
      996339712*a^6) / 41943040000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_8 (x : ℝ) (hl : 3/4 ≤ x) (hr : x ≤ 7/8) : 0 ≤ decrease x := by
  let a := 8*x-6
  let b := 7-8*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (15567808*b^6 +
      134814784*a^1*b^5 +
      438030800*a^2*b^4 +
      666260576*a^3*b^3 +
      487846948*a^4*b^2 +
      157034276*a^5*b^1 +
      18000555*a^6) / 655360000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_9 (x : ℝ) (hl : 7/8 ≤ x) (hr : x ≤ 29/32) : 0 ≤ decrease x := by
  let a := 32*x-28
  let b := 29-32*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (73730273280*b^6 +
      392173950976*a^1*b^5 +
      847922732288*a^2*b^4 +
      949343800576*a^3*b^3 +
      577336359760*a^4*b^2 +
      179910871064*a^5*b^1 +
      22440593763*a^6) / 2684354560000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_10 (x : ℝ) (hl : 29/32 ≤ x) (hr : x ≤ 59/64) : 0 ≤ decrease x := by
  let a := 64*x-58
  let b := 59-64*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (1436198000832*b^6 +
      7168634133440*a^1*b^5 +
      14530455228880*a^2*b^4 +
      15237078022432*a^3*b^3 +
      8677512755636*a^4*b^2 +
      2539779213628*a^5*b^1 +
      301326720627*a^6) / 171798691840000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_11 (x : ℝ) (hl : 59/64 ≤ x) (hr : x ≤ 15/16) : 0 ≤ decrease x := by
  let a := 64*x-59
  let b := 60-64*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (301326720627*b^6 +
      1076141433896*a^1*b^5 +
      1359323856976*a^2*b^4 +
      804130777856*a^3*b^3 +
      504369089792*a^4*b^2 +
      461051963392*a^5*b^1 +
      176305844224*a^6) / 171798691840000 by
    unfold a b decrease
    ring]
  positivity

private theorem decrease_12 (x : ℝ) (hl : 15/16 ≤ x) (hr : x ≤ 1) : 0 ≤ decrease x := by
  let a := 16*x-15
  let b := 16-16*x
  have ha : 0 ≤ a := by unfold a;linarith only [hl]
  have hb : 0 ≤ b := by unfold b;linarith only [hr]
  rw [show decrease x = (43043419*b^6 +
      841056512*a^1*b^5 +
      6855322432*a^2*b^4 +
      21886324736*a^3*b^3 +
      32742834176*a^4*b^2 +
      23342350336*a^5*b^1 +
      6429868032*a^6) / 41943040000 by
    unfold a b decrease
    ring]
  positivity

theorem decrease_nn (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1) : 0 ≤ decrease x := by
  rcases le_total x (1/4) with h|h
  · exact decrease_0 x hl h
  have ll := h
  rcases le_total x (1/2) with h|h
  · exact decrease_1 x ll h
  have ll := h
  rcases le_total x (5/8) with h|h
  · exact decrease_2 x ll h
  have ll := h
  rcases le_total x (21/32) with h|h
  · exact decrease_3 x ll h
  have ll := h
  rcases le_total x (43/64) with h|h
  · exact decrease_4 x ll h
  have ll := h
  rcases le_total x (87/128) with h|h
  · exact decrease_5 x ll h
  have ll := h
  rcases le_total x (11/16) with h|h
  · exact decrease_6 x ll h
  have ll := h
  rcases le_total x (3/4) with h|h
  · exact decrease_7 x ll h
  have ll := h
  rcases le_total x (7/8) with h|h
  · exact decrease_8 x ll h
  have ll := h
  rcases le_total x (29/32) with h|h
  · exact decrease_9 x ll h
  have ll := h
  rcases le_total x (59/64) with h|h
  · exact decrease_10 x ll h
  have ll := h
  rcases le_total x (15/16) with h|h
  · exact decrease_11 x ll h
  have ll := h
  exact decrease_12 x ll hr

theorem bound_deriv (x : ℝ) : HasDerivAt bound (-decrease x) x := by
  unfold bound decrease
  convert (((((
    (((hasDerivAt_const x (10010:ℝ)).sub ((hasDerivAt_id x).const_mul (131806:ℝ))).add
      (((hasDerivAt_id x).pow 2).const_mul (835574:ℝ))).sub
      (((hasDerivAt_id x).pow 3).const_mul (2834986:ℝ))).add
      (((hasDerivAt_id x).pow 4).const_mul (5401862:ℝ))).sub
      (((hasDerivAt_id x).pow 5).const_mul (5804205:ℝ))).add
      (((hasDerivAt_id x).pow 6).const_mul (3287260:ℝ))).sub
      (((hasDerivAt_id x).pow 7).const_mul (763700:ℝ))).div_const (10000:ℝ) using 1
  · rfl
  · norm_num;ring

theorem bound_anti : AntitoneOn bound (Icc (0:ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ =>
    (bound_deriv x).continuousAt.continuousWithinAt) (fun x _ =>
    (bound_deriv x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
  have h := interior_subset hx
  rw [(bound_deriv x).deriv]
  exact neg_nonpos.mpr (decrease_nn x h.1 h.2)

theorem bound_pos (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < bound u :=
  (by norm_num [bound] : 0 < bound 1).trans_le
    (bound_anti hu (right_mem_Icc.2 zero_le_one) hu.2)

theorem bound_majorant : Majorant bound := by
  intro u hu s hs
  have hB := bound_pos u hu
  have hu0 := hu.1
  have hv := sub_nonneg.2 hu.2
  have hs0 := hs.1
  rcases hu0.eq_or_lt with hz|hp
  · subst u
    simp only [zero_mul]
    positivity
  rcases le_total u (1/3) with h|h
  · exact low_cross hp h hB hs.1 (gapD_nn u hu.1 h)
  rcases le_total u (1/2) with hl|hl
  · exact endpoint_cross h hl hs (sub_nonneg.mp (excess_nn u h hl))
  have h₁ := mul_le_of_le_one_right hv hs.2
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu0 hv) (by linarith only [hl,h₁])).trans
    (by positivity)

#print axioms bound_anti
#print axioms bound_majorant
end Response.SATSign.Tagged
