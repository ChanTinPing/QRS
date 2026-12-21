module

public import SATEnergyPhysicalFactory
public import Response.SATGraph.MacroMean
@[expose] public section

/-!
# Concentrate the actual macro socket-mark histogram

A mark may carry the complete local word, type and incoming position.
No within-macro independence is assumed. Averaging under the actual
factory law preserves the original iid macro marginal, including
on its rejected tapes. This is the histogram needed for typed local
weak sampling, not the color-only concentration used for feasibility.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

-- Allow the fixed finite powers without Lean 4.37.1's exponent warning.
set_option exponentiation.threshold 512

section Mark
variable {X J Z : Type} [Fintype X] [Fintype J] [Nonempty J] [Fintype Z]

def macroMarkLaw (q : Probe.Law X) (mark : X → J → Z) : Probe.Law Z :=
  Response.SATGraph.mix q (fun x => Response.SATGraph.push (Probe.uniform J) (mark x))

def empiricalMacroMarkLaw (n : ℕ) [NeZero n] (mark : X → J → Z) (x : Fin n → X) : Probe.Law Z :=
  macroMarkLaw (Response.SATGraph.push (Probe.uniform (Fin n)) x) mark

theorem macroMarkLaw_weight (q : Probe.Law X) (mark : X → J → Z) (z : Z) :
    (macroMarkLaw q mark).w z =
      Probe.avg q (fun x => Probe.avg (Probe.uniform J) (fun j => if mark x j=z then (1:ℝ) else 0)) := by
  let f := fun y : Z => if y=z then (1:ℝ) else 0
  have he (p : Probe.Law Z) : Probe.avg p f = p.w z := by
    unfold Probe.avg f
    simp [mul_ite]
  rw [← he]
  simp [macroMarkLaw,f,Response.SATGraph.avg_mix]

theorem iid_macro_mark_histogram (q : Probe.Law X) (mark : X → J → Z) (n : ℕ) [NeZero n] :
    Probe.avg (Probe.iid q (Fin n)) (fun x => ∑ z,
      |(empiricalMacroMarkLaw n mark x).w z-(macroMarkLaw q mark).w z|) ≤
      (Fintype.card Z : ℝ)/√(n:ℝ) := by
  rw [Probe.avg_sum]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)/√(n:ℝ)) (fun z _ => ?_)).trans_eq (by simp [div_eq_mul_inv])
  let f := fun x => Probe.avg (Probe.uniform J) (fun j => if mark x j=z then (1:ℝ) else 0)
  have hf (x : X) : 0≤f x ∧ f x≤1 := by
    exact ⟨Probe.nonneg _ (fun j => by split <;> norm_num),
      (Probe.mono (Probe.uniform J) (g:=fun _ => 1) (fun j => by split <;> norm_num)).trans_eq
        (Probe.avg_const _ _)⟩
  have he (x : Fin n → X) : (empiricalMacroMarkLaw n mark x).w z = Probe.avg (Probe.uniform _) (fun a => f (x a)) := by
    unfold empiricalMacroMarkLaw
    rw [macroMarkLaw_weight,Response.SATGraph.avg_push]
  have hs (x : Fin n → X) : |(empiricalMacroMarkLaw n mark x).w z-(macroMarkLaw q mark).w z| =
      |Probe.avg (Probe.uniform (Fin n)) (fun a => f (x a))-Probe.avg q f| := by
    rw [he,macroMarkLaw_weight]
  simp_rw [hs]
  exact Response.SATGraph.uniform_dev q f (show (0:ℝ)≤1 by norm_num) hf n
end Mark

section Physical
variable {α : ℝ} (F : PaperFactory α)

theorem factoryPhysical_macro_avg (t : ℕ) (f : (Fin (t^400) → F.X) → ℝ) :
    Probe.avg (factoryPhysicalLaw F t) (fun w => f w.1.1) =
      Probe.avg (Probe.iid F.sampler.q (Fin (t^400))) f := by
  unfold factoryPhysicalLaw physicalBaseLaw
  rw [Response.SATGraph.avg_stacked]
  simp only [Probe.avg_const,Bipartite.sample,Response.SATGraph.avg_joint]

theorem factoryActual_mark_histogram {Z : Type} [Fintype Z] (t : ℕ) [NeZero (t^400)]
    (mark : F.X → Fin (F.u*3) → Z) :
    Probe.avg (factoryPhysicalLaw F t) (fun w => ∑ z,
      |(empiricalMacroMarkLaw (t^400) mark w.1.1).w z-(macroMarkLaw F.sampler.q mark).w z|) ≤
      (Fintype.card Z : ℝ)/√((t^400:ℕ):ℝ) := by
  let _ : Nonempty (Fin (F.u*3)) := ⟨⟨0,Nat.mul_pos (NeZero.pos _) (by decide)⟩⟩
  rw [factoryPhysical_macro_avg F t (fun x => ∑ z,|(empiricalMacroMarkLaw (t^400) mark x).w z-(macroMarkLaw F.sampler.q mark).w z|)]
  exact iid_macro_mark_histogram F.sampler.q mark (t^400)
end Physical

#print axioms iid_macro_mark_histogram
#print axioms factoryActual_mark_histogram
end Response.SATModel.EnergyBridge
