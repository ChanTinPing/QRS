module

public import SATDotNorthScalarAll
public import NorthSymAll
@[expose] public section

/-! The actual 2496 by 2496 integer matrix. No finite certificate,
optimizer or even stationarity hypotheses remain in the window test. -/
noncomputable section
namespace NorthCert
open Response.SATSign.Middle.NorthFinite
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)

attribute [local irreducible] A Response.SATSign.Middle.NorthFinite.score

theorem actual_windows : ∀ q ∈ rayBands, RayWindowNegative A q := by
  refine Scalar.all_windows (A := A) A_symmetric ?_
  intro d hd
  simp only [allData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Band0.products
  · exact Band1.products
  · exact Band2.products
  · exact Band3.products
  · exact Band4.products
  · exact Band5.products
  · exact Band6.products
  · exact Band7.products

theorem actual_middle_score {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hκ : 0.74 ≤ physicalKappa rate ν) (hl : 0.315 ≤ mixed ν 2 0)
    (hu : mixed ν 2 0 ≤ 0.393) :
    score (fun i j => decodeZ rayY (A i j)) (fun _ => 0)
      rayWeight rayOld rayR rayErr (rayX ν) < 0 :=
  ray_middle_negative (ν := ν) hc hκ hl hu (A := A) actual_windows
    (K := fun i j => decodeZ rayY (A i j)) (fun _ _ => le_rfl) (c := rayErr) le_rfl

#print axioms actual_windows
#print axioms actual_middle_score
end NorthCert
