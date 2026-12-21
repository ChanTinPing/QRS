module

public import SATEnergyFactoryConditionalMarks
public import SATEnergyActualMarkedReservoir
@[expose] public section

/-!
# The actual full opposite-color draw is the empirical conditional mark

Condition the full uniform socket law on its actual color, then read
the mark. It agrees with first taking the empirical mark law and
conditioning that same mark on its (deterministic) color. This connects
the two independent bounds without assuming that a symbol or word is
independent of the revealed physical transcript.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
namespace Response.SATModel.EnergyBridge

section ConditionalSocket
variable {X Z A : Type} [Fintype X] [Nonempty X] [Fintype Z] [Fintype A]

theorem uniformColorConditional_read (tag : X → Z) (color : Z → A) (a : A)
    [Nonempty {x : X // color (tag x)=a}] (g : Z → ℝ) :
    Probe.avg (colorConditional color (Response.SATGraph.push (Probe.uniform X) tag) a) g =
      Probe.avg (Probe.uniform {x : X // color (tag x)=a}) (fun x => g (tag x.val)) := by
  let K := deterministicMarkColor color
  let q := Response.SATGraph.push (Probe.uniform X) tag
  let P := fun x => color (tag x)=a
  have hK : (fun x => (K (tag x)).w a) = fun x => if P x then 1 else 0 := by
    funext x
    unfold K deterministicMarkColor P
    by_cases h : color (tag x)=a
    · simp [atom,h]
    · simp [atom,h]
  have hr : (mix q K).w a = Probe.avg (Probe.uniform X) (fun x => if P x then 1 else 0) := by
    change Probe.avg q (fun z => (K z).w a) = _
    rw [Response.SATGraph.avg_push,hK]
  have hp : 0 < (mix q K).w a := by
    rw [hr,uniform_indicator_mass P]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (by
      obtain ⟨x⟩ := (inferInstance : Nonempty {x : X // P x})
      exact ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩))) (Nat.cast_pos.mpr Fintype.card_pos)
  have h1 := posterior_avg q K a g
  rw [Response.SATGraph.avg_push] at h1
  simp_rw [congrFun hK] at h1
  have h2 := Pins.bayes (Probe.uniform X) (keep P) (fun x => g (tag x))
  rw [uniform_actual_history_fibre] at h2
  have hprob : prob (Probe.uniform X) (keep P) = (mix q K).w a := by
    rw [hr]
    rfl
  rw [hprob] at h2
  change (mix q K).w a * Probe.avg (Probe.uniform {x : X // P x}) (fun x => g (tag x.val)) =
    Probe.avg (Probe.uniform X) (fun x => (if P x then 1 else 0)*g (tag x)) at h2
  change Probe.avg (posterior q K a) g = _
  exact mul_left_cancel₀ hp.ne' (h1.trans h2.symm)
end ConditionalSocket

#print axioms uniformColorConditional_read
end Response.SATModel.EnergyBridge
