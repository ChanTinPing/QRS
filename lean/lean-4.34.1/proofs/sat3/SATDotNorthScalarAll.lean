import SATDotNorthScalarBand0
import SATDotNorthScalarBand1
import SATDotNorthScalarBand2
import SATDotNorthScalarBand3
import SATDotNorthScalarBand4
import SATDotNorthScalarBand5
import SATDotNorthScalarBand6
import SATDotNorthScalarBand7
import SATDotRayBox

/-! Close the finite 8-band check on the same matrix used in each
ray product. This theorem does not infer the upstream matrix majorant. -/
open Response.SATSign.Middle.NorthFinite
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Scalar

def Products (A : RayIndex → RayIndex → ℤ) (d : RayData) : Prop :=
  RayProducts A (fun i=>vec d.t i.val) (fun i=>vec d.p i.val)
    (fun i=>vec d.m i.val) (fun i=>vec128 d.row i.val)
    (fun i=>vec128 d.tot i.val) (fun i=>vec128 d.dif i.val)

theorem negative {q : RayBand} {d : RayData} {xs : List ℕ} {A : RayIndex → RayIndex → ℤ}
    {cost : ℤ} (h : Receipt q d xs 0 2496 cost)
    (hs : ∀ i j, A i j = A j i) (hp : Products A d)
    (he : rayBill q + decodeZ (rayY*rayY) cost < 0) : RayWindowNegative A q := by
  intro x hx
  have hb := bound h.rows h.size hs hp (rayBill q) x hx
  rw [h.sum] at hb
  have hr : (1-decodeZ 1000000000 373913589) = rayR := by norm_num [rayR,decodeZ]
  rw [hr] at hb
  exact hb.trans_lt he

theorem all_windows {A : RayIndex → RayIndex → ℤ} (hs : ∀ i j, A i j = A j i)
    (hp : ∀ d ∈ allData, Products A d) : ∀ q ∈ rayBands, RayWindowNegative A q := by
  intro q hq
  simp only [rayBands,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact negative Band0.b0_2496ok hs (hp NorthCert.Band0.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      exact Or.inl trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band0.window,decodeZ,rayY])
  · exact negative Band1.b0_2496ok hs (hp NorthCert.Band1.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; exact Or.inl trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band1.window,decodeZ,rayY])
  · exact negative Band2.b0_2496ok hs (hp NorthCert.Band2.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; exact Or.inl trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band2.window,decodeZ,rayY])
  · exact negative Band3.b0_2496ok hs (hp NorthCert.Band3.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; exact Or.inl trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band3.window,decodeZ,rayY])
  · exact negative Band4.b0_2496ok hs (hp NorthCert.Band4.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; exact Or.inl trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band4.window,decodeZ,rayY])
  · exact negative Band5.b0_2496ok hs (hp NorthCert.Band5.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; right; exact Or.inl trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band5.window,decodeZ,rayY])
  · exact negative Band6.b0_2496ok hs (hp NorthCert.Band6.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; right; right; exact Or.inl trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band6.window,decodeZ,rayY])
  · exact negative Band7.b0_2496ok hs (hp NorthCert.Band7.data (by
      simp only [allData,List.mem_cons,List.not_mem_nil,or_false]
      right; right; right; right; right; right; right; trivial
    )) (by norm_num [rayBill,rayErr,rayTheta,Band7.window,decodeZ,rayY])
#print axioms all_windows
end NorthCert.Scalar
