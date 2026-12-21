module

public import SATDotRayPull
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT Response.SAT.Reflection Response.SAT.Reflection.Ray
open Response.SATSign.Schur (binMass binMass_nonneg)
open Response.SATModel.Field.Mesh.Ray (point coin pin pin_eval point_pos coin_nn)
open Response.SATModel.Boundary (prior)
open Markov.Schur (y)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096



def complement (z : ER.UnitInterval) : ER.UnitInterval :=
  ⟨1-z.val, sub_nonneg.mpr z.property.2,sub_le_self _ z.property.1⟩
def reversePair (p : Input) : Input := (complement p.1,complement p.2)
theorem reverse_cont : Continuous reversePair := by unfold reversePair complement;fun_prop
def work (u : Arms.Idx) := W0 (point u.2).val (point u.1).val

theorem split_den (u : Arms.Idx) (z : ER.UnitInterval) :
    den (fade u) (active u*(complement z).val) = work u * Perspective.d (Arms.v u) z := by
  have hh : work u * Arms.v u = fade u * active u := (fixed_pair u).hv
  have hg : 1 - work u = fade u*(1-active u) := (fixed_pair u).hW
  simp only [Perspective.d,den,complement,mul_sub (work u),←mul_assoc (work u),hh]
  linarith only [hg]

theorem split_fraction (u : Arms.Idx) (z : ER.UnitInterval) :
    fade u*(active u*(complement z).val) / den (fade u) (active u*(complement z).val)
      = Arms.v u * Perspective.x (Arms.v u) z := by
  have hw : 0 < work u := (fixed_pair u).hw
  have hh : work u * Arms.v u = fade u * active u := (fixed_pair u).hv
  rw [split_den,←mul_assoc,←hh,Perspective.x,←mul_div_assoc,mul_assoc,
    mul_div_mul_left _ _ hw.ne']
  rfl

theorem pull_rev (u : Arms.Idx) (a : ix) (z : Input) :
    pull u a (reversePair z) =
      Observation.coeff a.1 * Arms.v u^(a.1+2+a.2) *
      (Perspective.F (Arms.v u) (a.1+2) z.2 * Perspective.price (Arms.v u) a.2 z.1) := by
  have hw : 0 < work u := (fixed_pair u).hw
  have hd := Perspective.d_pos (Arms.v_mem u) z.2
  have hx := Perspective.d_pos (Arms.v_mem u) z.1
  have hh : work u * Arms.v u = fade u * active u := (fixed_pair u).hv
  simp only [pull,innerRead,value,reversePair,split_fraction]
  simp only [split_den,Perspective.F,Perspective.price,
    pow_add]
  rw [←mul_assoc (fade u),←hh]
  simp only [Perspective.x,complement,mul_pow]
  field_simp

def priceRead (u : Arms.Idx) (a : ix) (z : Input) :=
  Perspective.F (Arms.v u) (a.1+2) z.2 * Perspective.price (Arms.v u) a.2 z.1

theorem reverse_eval (μ : ChannelLaw) (u : Arms.Idx) (a : ix) :
    (∫ z, pull u a z ∂(hit μ μ).toMeasure) =
      Observation.coeff a.1 * Arms.v u^(a.1+2+a.2) *
      ∫ z, priceRead u a z ∂(Perspective.report μ).toMeasure := by
  have he : (hit μ μ).toMeasure = (coupled μ μ).map (pairWith avoid) := rfl
  have he' : (Perspective.report μ).toMeasure = (coupled μ μ).map (pairWith mult) := rfl
  have hc : Continuous (priceRead u a) :=
    ((Perspective.fc (Arms.v_mem u) _).comp continuous_snd).mul
      ((Perspective.pc (Arms.v_mem u) _).comp continuous_fst)
  rw [he,he',integral_map (pair_cont avoid_cont).measurable.aemeasurable
    (pull_cont u a).aestronglyMeasurable,
    integral_map (pair_cont mult_cont).measurable.aemeasurable hc.aestronglyMeasurable,
    ←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => pull_rev u a (pairWith mult z))

#print axioms reverse_eval
end Response.SATSign.Middle.NorthFinite.Atom.Race
