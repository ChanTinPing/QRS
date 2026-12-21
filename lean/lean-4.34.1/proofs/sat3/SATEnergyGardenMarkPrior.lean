module

public import SATEnergyAdaptiveMarkBudget
public import SATEnergyPhysicalColourFibres
@[expose] public section

/-!
# The actual ideal colour oracle has the original positive Garden prior

An ideal fresh opposite socket is drawn from the macro/position mark
law, conditioned on its matching colour. The unconditional colour
marginal on both sides is exactly Garden.p by its literal pile
identities. Thus adaptive choice of a supported target colour needs
no newly assumed positivity or independent redraw of the transcript.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

variable {A X D : Type} [Fintype A] [Fintype X] {b : ℕ} [NeZero b]

def rawMacroPositionLaw (q : Probe.Law X) : Probe.Law (X × Fin b) :=
  macroMarkLaw q (fun x i => (x,i))

theorem macroPosition_colors (q : Probe.Law X) (color : X → Fin b → A) (p : Probe.Law A)
    (h : ∀ a,Probe.avg q (fun x => (pile (color x) a:ℝ))=b*p.w a) :
    Response.SATGraph.push (rawMacroPositionLaw (b:=b) q) (fun z => color z.1 z.2) = p := by
  apply Response.SATGraph.law_ext
  intro g
  rw [Response.SATGraph.avg_push]
  have hAt (a : A) : (Response.SATGraph.push (rawMacroPositionLaw (b:=b) q)
    (fun z => color z.1 z.2)).w a = p.w a := by
    let f := fun y : A => if y=a then (1:ℝ) else 0
    have hRead (q' : Probe.Law A) : Probe.avg q' f = q'.w a := by
      simp [Probe.avg,f,mul_ite]
    rw [← hRead,Response.SATGraph.avg_push]
    unfold rawMacroPositionLaw macroMarkLaw
    simp only [Response.SATGraph.avg_mix,Response.SATGraph.avg_push]
    have hUniform (x : X) :
        Probe.avg (Probe.uniform (Fin b)) (fun j => f (color x j)) = (pile (color x) a:ℝ)/b := by
      unfold f
      rw [uniform_indicator_mass,Fintype.card_fin]
      unfold pile
      rw [Fintype.card_subtype]
    simp_rw [hUniform,div_eq_mul_inv]
    rw [Probe.scale_right,h]
    have hb : (b:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    field_simp [hb]
  rw [← Response.SATGraph.avg_push]
  unfold Probe.avg
  simp_rw [hAt]

theorem gardenPosition_left_colors (G : Garden A X D b) :
    Response.SATGraph.push (rawMacroPositionLaw (b:=b) G.q) (fun z => G.left z.1 z.2) = G.p :=
  macroPosition_colors G.q G.left G.p G.ml

theorem gardenPosition_right_colors (G : Garden A X D b) :
    Response.SATGraph.push (rawMacroPositionLaw (b:=b) G.q) (fun z => G.right z.1 z.2) = G.p :=
  macroPosition_colors G.q G.right G.p G.mr

theorem gardenPosition_right_positive (G : Garden A X D b) (a : A) :
    0 < (Response.SATGraph.push (rawMacroPositionLaw (b:=b) G.q)
      (fun z => G.right z.1 z.2)).w a := by rw [gardenPosition_right_colors]; exact G.hp a

#print axioms gardenPosition_left_colors
#print axioms gardenPosition_right_colors
end Response.SATModel.EnergyBridge
