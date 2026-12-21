module

public import Response.SATModel.Metrization
public import Response.SATSign.OrbitBoxClosed
@[expose] public section

/-!
# A compact selection lemma

Work in the actual law space. A residual minimizer on a closed ball is
a fixed point. The ball need not contain the half-initialized orbit.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Filter Set
open ER (Law)
open scoped RealInnerProductSpace Topology

def Box : Set Law :=
  {P | SATSign.InOrbitLimits P ∧ SAT.Regular P ∧ invMoment P ≤ 5}

def Cell (w : Weight) (t : Space) (R : ℝ) : Set Law :=
  Box ∩ (fun P => w.size (vector P - t)) ⁻¹' Iic R

variable {P Q : Law} {d ρ R : ℝ} {w : Weight} {t : Space}

theorem cell_compact (w : Weight) (t : Space) (R : ℝ) : IsCompact (Cell w t R) := by
  have hc : ContinuousOn (fun P => w.size (vector P - t)) Box := by
    intro x hx
    have hvec := w.weak (f := id) (l := 𝓝[Box] x) (P := x)
      nhdsWithin_le_nhds hx.2.1 hx.2.2 (by
        filter_upwards [self_mem_nhdsWithin] with y hy using hy.2)
    simpa only [ContinuousWithinAt,Weight.size,Weight.mul_sub,id] using
      (hvec.sub_const (w.root.mul t)).norm
  exact (hc.preimage_isClosed_of_isClosed (SATSign.isClosed_regular_box 5) isClosed_Iic).isCompact

theorem cell_exists {F : Law → Law} (hw : ∀ i, 0 < w i)
    (hr : ρ < 1) (hne : (Cell w t R).Nonempty)
    (hself : MapsTo F (Cell w t R) (Cell w t R))
    (h : ∀ P ∈ Box, ∀ Q ∈ Box,
      w.size (vector (F Q) - vector (F P)) ≤ ρ*w.size (vector Q - vector P)) :
    ∃ P ∈ Cell w t R, F P = P := by
  let res := fun P : Law => w.size (vector (F P) - vector P)
  have hc : ContinuousOn res (Cell w t R) := by
    intro x hx
    have hvec := w.weak (f := id) (l := 𝓝[Cell w t R] x) (P := x)
      nhdsWithin_le_nhds hx.1.2.1 hx.1.2.2 (by
        filter_upwards [self_mem_nhdsWithin] with y hy using hy.1.2)
    have hF : Tendsto (fun y => w.root.mul (vector (F y))) (𝓝[Cell w t R] x)
        (𝓝 (w.root.mul (vector (F x)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hvec).const_mul ρ
      rw [mul_zero] at hh
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
        (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simpa only [Weight.size,Weight.mul_sub,id] using h x hx.1 y hy.1
    simpa only [ContinuousWithinAt,res,Weight.size,Weight.mul_sub,id] using (hF.sub hvec).norm
  obtain ⟨x,hx,hmin⟩ := (cell_compact w t R).exists_isMinOn hne hc
  have hu : res x ≤ ρ * res x := (hmin (hself hx)).trans (h x hx.1 (F x) (hself hx).1)
  have hp : 0 ≤ res x := w.size_nonneg _
  have hz : res x = 0 := by
    rcases hp.eq_or_lt with he|he
    · exact he.symm
    exact False.elim ((not_lt.mpr hu) (by simpa using mul_lt_mul_of_pos_right hr he))
  exact ⟨x,hx,vector_faithful (hself hx).1.2.1 hx.1.2.1 (Weight.size_eq hw hz)⟩

theorem cell_unique {F : Law → Law} (hw : ∀ i, 0 < w i) (hr : ρ < 1)
    (h : ∀ P ∈ Box, ∀ Q ∈ Box,
      w.size (vector (F Q) - vector (F P)) ≤ ρ*w.size (vector Q - vector P))
    (hp : P ∈ Box) (hq : Q ∈ Box) (hx : F P = P) (hy : F Q = Q) : P = Q := by
  have hu := h Q hq P hp
  rw [hx,hy] at hu
  apply vector_faithful hp.2.1 hq.2.1
  apply Weight.size_eq hw
  rcases (w.size_nonneg (vector P - vector Q)).eq_or_lt with he|he
  · exact he.symm
  exact False.elim ((not_lt.mpr hu) (by simpa using mul_lt_mul_of_pos_right hr he))

#print axioms cell_exists
end Response.SATModel.Field
