module

public import SATDotRayField
public import SATDotRayY
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT
open Response.SAT.Reflection Response.SAT.Reflection.Ray
open Response.SATSign.DotMoment
open Response.SATModel.Field.Mesh.Ray (point coin pin pin_eval)
open Response.SATModel.Boundary (prior)
open Markov.Schur (y rent rentK rad)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem self_read (ν : ChannelLaw) (hv : Calibrated prior ν)
    (n : ℕ) (i : ix) (hi : i ∈ Markov.Schur.grid n) :
    propagated m0 (m1 ν) ref (i.1+2) i.2 =
      ∑ a ∈ Markov.Schur.grid n, field i a * y ν a := by
  rw [merge_delta ref m0 (m1 ν) (End.blind_eq pin)]
  have hh := mem_product.mp hi
  rw [ref_eval (fun p => Reflection.Ray.shift p (deltaF m0 (m1 ν)) (i.1+2) i.2)
    (shiftCont _ _ _)]
  simp_rw [thin_y ν hv _ (mem_range.mp hh.1) (mem_range.mp hh.2),mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [field,sum_mul]
  apply sum_congr rfl
  intro j _
  unfold draw
  ring

theorem averaged (ν : ChannelLaw) (hv : Calibrated prior ν)
    (n : ℕ) (i : ix) (hi : i ∈ Markov.Schur.grid n) :
    Observation.coeff i.1 * (propagated m0 (m1 ν) ref (i.1+2) i.2)^2 =
      ∑ a ∈ Markov.Schur.grid n, ∑ b ∈ Markov.Schur.grid n,
      Observation.coeff i.1 * (field i a * field i b) * (y ν a * y ν b) := by
  rw [self_read ν hv n i hi,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  ring

theorem pos_full (ν : ChannelLaw) (hv : Calibrated prior ν) (n : ℕ) :
    Reflection.Ray.charge n (propagated m0 (m1 ν) ref) ≤ rentK ν n := by
  have he : Reflection.Ray.charge n (propagated m0 (m1 ν) ref) =
      ∑ i ∈ Markov.Schur.grid n, Observation.coeff i.1 *
      (propagated m0 (m1 ν) ref (i.1+2) i.2)^2 := by
    rw [Markov.Schur.grid,sum_product];rfl
  rw [he,sum_congr rfl (averaged ν hv n),sum_comm,rentK]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (aggregate n a b) (mul_nonneg
    (jointDefect_nonneg hv _ _) (jointDefect_nonneg hv _ _))).trans_eq ?_
  unfold rent Observation.coeff rad weight y Flux.response
  ring

#print axioms pos_full
end Response.SATSign.Middle.NorthFinite.Atom.Race
