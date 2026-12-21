module

public import Response.SAT.Jet
public import Mathlib.Tactic.Positivity
@[expose] public section
open Real Finset
noncomputable section
namespace Response.SAT.Reflection

def plus : Jet :=
  ⟨⟨50182500000,321869250000,631328000000⟩,
    ⟨7735331280,477744963672,-397048000000⟩,
    ⟨0,65993786328,-234280000000⟩⟩

namespace Plus

def residual (x : ℝ) :=
  (22607582535014400)*x^0 +
  (1891488383769600)*x^1 +
  (-49767946000819200)*x^2 +
  (-23641938869472000)*x^3 +
  (20976760473419520)*x^4 +
  (22567461320511360)*x^5 +
  (11345446986318720)*x^6 +
  (4021371664741200)*x^7 +
  (1133682521964080)*x^8 +
  (269257602239784)*x^9

set_option maxHeartbeats 4000000 in
theorem inside {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 161/200) : 0 ≤ residual x := by
  let y := 161/200-x
  have hy : 0 ≤ y := sub_nonneg.mpr h
  have he : residual x =
      (1653583179703910400000000000000000000/10383286663954563863)*x^0*y^9 +
      (14993619453371547648000000000000000000/10383286663954563863)*x^1*y^8 +
      (58061040145906378014720000000000000000/10383286663954563863)*x^2*y^7 +
      (17800692630206372333568000000000000000/1483326666279223409)*x^3*y^6 +
      (22897537807422523510182297600000000000/1483326666279223409)*x^4*y^5 +
      (17690517269131719914729524224000000000/1483326666279223409)*x^5*y^4 +
      (7633560823639166916364349168640000000/1483326666279223409)*x^6*y^3 +
      (10111899506804902048588892939184000000/10383286663954563863)*x^7*y^2 +
      (122821245837956589577096546259728000/10383286663954563863)*x^8*y^1 +
      (13942512207487287164198337223053592/10383286663954563863)*x^9*y^0 := by
    unfold residual y
    ring
  rw [he]
  positivity

set_option maxHeartbeats 4000000 in
theorem outside {x : ℝ} (h : 161/200 ≤ x) : 0 ≤ residual x := by
  let y := x-161/200
  have hy : 0 ≤ y := sub_nonneg.mpr h
  have he : residual x =
      (12199698181551376268673545070171893/64000000000000000000)*y^0 +
      (14463934942548885329828743194317/320000000000000000)*y^1 +
      (81279199125462392569228165584797/400000000000000)*y^2 +
      (790473883654761496218745095113/2000000000000)*y^3 +
      (6806188652492748499935831499/20000000000)*y^4 +
      (17945609180997855727868059/100000000)*y^5 +
      (16593731436627982123673/250000)*y^6 +
      (22004713478851965197/1250)*y^7 +
      (77111346254782877/25)*y^8 +
      (269257602239784)*y^9 := by
    unfold residual y
    ring
  rw [he]
  positivity

theorem twelfth (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (plus.route 12).eval x := by
  have he : plus.route 12 =
      ⟨⟨0,0,0⟩,
    ⟨7735331280,663392914392,6356955293024⟩,
    ⟨0,270310548799488,662252412796928⟩⟩ := by rfl
  rw [he]
  norm_num [Jet.eval,Coeff.eval]
  positivity

set_option maxHeartbeats 4000000 in
theorem lower {x : ℝ} (hx : 0 ≤ x) : 0 ≤ plus.eval x := by
  have h : 0 ≤ residual x := (le_total x (161/200)).elim (inside hx) outside
  apply le_trans _ (Jet.lower 12 plus twelfth hx)
  have he : plus.poly 12 x = x^2 * residual x / 39916800 := by
    norm_num [Jet.poly,Finset.sum_range_succ,Jet.route,Jet.zero,Jet.step,Coeff.step,
      Nat.factorial,plus,residual]
    ring
  rw [he]
  positivity
end Plus
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Plus.lower
