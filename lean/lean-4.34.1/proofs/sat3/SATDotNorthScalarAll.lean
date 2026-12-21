module

public import SATDotNorthScalarBand0
public import SATDotNorthScalarBand1
public import SATDotNorthScalarBand2
public import SATDotNorthScalarBand3
public import SATDotNorthScalarBand4
public import SATDotNorthScalarBand5
public import SATDotNorthScalarBand6
public import SATDotNorthScalarBand7
public import SATDotRayBox
@[expose] public section

/-! Close the finite 8-band check on the same matrix used in each
ray product. This theorem does not infer the upstream matrix majorant. -/
open Response.SATSign.Middle.NorthFinite
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Scalar

def Products (A : RayIndex → RayIndex → ℤ) (d : RayData) : Prop :=
  RayProducts A (fun i=>vec d.t i.val) (fun i=>vec d.p i.val)
    (fun i=>vec d.m i.val) (fun i=>vec128 d.row i.val)
    (fun i=>vec128 d.tot i.val) (fun i=>vec128 d.dif i.val)

section
attribute [local irreducible] score
theorem negative {q : RayBand} {d : RayData} {xs : List ℕ} {A : RayIndex → RayIndex → ℤ}
    {cost : ℤ} (h : Receipt q d xs 0 2496 cost)
    (hs : ∀ i j, A i j = A j i) (hp : Products A d)
    (he : rayBill q + decodeZ (rayY*rayY) cost < 0) : RayWindowNegative A q := by
  intro x hx
  have hb := bound h.rows h.size hs hp (rayBill q) x hx
  rw [h.sum] at hb
  have hr : (1-decodeZ 1000000000 373913589) = rayR := by norm_num [rayR,decodeZ]
  rw [hr] at hb
  let v : ℝ := score (fun i j => decodeZ rayY (A i j))
    (fun i => decodeZ (rayY*rayY) (rayPrice q i)) (fun i => 1/(rayV i:ℝ))
    (fun i => decodeZ rayY (rayN i)) rayR (rayBill q) x
  change v < (0 : ℝ)
  change v ≤ rayBill q + decodeZ (rayY*rayY) cost at hb
  exact lt_of_le_of_lt (a := v) (b := rayBill q + decodeZ (rayY*rayY) cost)
    (c := (0 : ℝ)) hb he

end

theorem all_windows {A : RayIndex → RayIndex → ℤ} (hs : ∀ i j, A i j = A j i)
    (hp : ∀ d ∈ allData, Products A d) : ∀ q ∈ rayBands, RayWindowNegative A q := by
  intro q hq
  simp only [rayBands,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change RayWindowNegative A Band0.window
    have hprod : Products A NorthCert.Band0.data := hp NorthCert.Band0.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      exact Or.inl trivial)
    have hnum : rayBill Band0.window + decodeZ (rayY*rayY) (-10418514285956605525) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band0.window,decodeZ,rayY]
    exact @negative Band0.window NorthCert.Band0.data Band0.b0_2496 A
      (-10418514285956605525) Band0.b0_2496ok hs hprod hnum
  · change RayWindowNegative A Band1.window
    have hprod : Products A NorthCert.Band1.data := hp NorthCert.Band1.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; exact Or.inl trivial)
    have hnum : rayBill Band1.window + decodeZ (rayY*rayY) (-29356111779026460480) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band1.window,decodeZ,rayY]
    exact @negative Band1.window NorthCert.Band1.data Band1.b0_2496 A
      (-29356111779026460480) Band1.b0_2496ok hs hprod hnum
  · change RayWindowNegative A Band2.window
    have hprod : Products A NorthCert.Band2.data := hp NorthCert.Band2.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; exact Or.inl trivial)
    have hnum : rayBill Band2.window + decodeZ (rayY*rayY) (-71676255769168501062) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band2.window,decodeZ,rayY]
    exact @negative Band2.window NorthCert.Band2.data Band2.b0_2496 A
      (-71676255769168501062) Band2.b0_2496ok hs hprod hnum
  · change RayWindowNegative A Band3.window
    have hprod : Products A NorthCert.Band3.data := hp NorthCert.Band3.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; exact Or.inl trivial)
    have hnum : rayBill Band3.window + decodeZ (rayY*rayY) (-92831547207203914047) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band3.window,decodeZ,rayY]
    exact @negative Band3.window NorthCert.Band3.data Band3.b0_2496 A
      (-92831547207203914047) Band3.b0_2496ok hs hprod hnum
  · change RayWindowNegative A Band4.window
    have hprod : Products A NorthCert.Band4.data := hp NorthCert.Band4.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; exact Or.inl trivial)
    have hnum : rayBill Band4.window + decodeZ (rayY*rayY) (-117025042576547973830) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band4.window,decodeZ,rayY]
    exact @negative Band4.window NorthCert.Band4.data Band4.b0_2496 A
      (-117025042576547973830) Band4.b0_2496ok hs hprod hnum
  · change RayWindowNegative A Band5.window
    have hprod : Products A NorthCert.Band5.data := hp NorthCert.Band5.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; right; exact Or.inl trivial)
    have hnum : rayBill Band5.window + decodeZ (rayY*rayY) (-128656337815648072127) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band5.window,decodeZ,rayY]
    exact @negative Band5.window NorthCert.Band5.data Band5.b0_2496 A
      (-128656337815648072127) Band5.b0_2496ok hs hprod hnum
  · change RayWindowNegative A Band6.window
    have hprod : Products A NorthCert.Band6.data := hp NorthCert.Band6.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; right; right; exact Or.inl trivial)
    have hnum : rayBill Band6.window + decodeZ (rayY*rayY) (-135966341010506932395) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band6.window,decodeZ,rayY]
    exact @negative Band6.window NorthCert.Band6.data Band6.b0_2496 A
      (-135966341010506932395) Band6.b0_2496ok hs hprod hnum
  · change RayWindowNegative A Band7.window
    have hprod : Products A NorthCert.Band7.data := hp NorthCert.Band7.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; right; right; right; trivial)
    have hnum : rayBill Band7.window + decodeZ (rayY*rayY) (-144289992142144637653) < 0 := by
      norm_num [rayBill,rayErr,rayTheta,Band7.window,decodeZ,rayY]
    exact @negative Band7.window NorthCert.Band7.data Band7.b0_2496 A
      (-144289992142144637653) Band7.b0_2496ok hs hprod hnum
#print axioms all_windows
end NorthCert.Scalar
