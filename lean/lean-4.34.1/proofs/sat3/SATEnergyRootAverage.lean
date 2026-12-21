module

public import SATEnergyFactoryRepeatBill
@[expose] public section

/-! Average a fixed-root comparison under the original two-stage physical law,
charging at most one on tapes outside the genuine good band. This uses no
positivity of conditional good-tape probability and no concentration of two roots. -/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph Response.ER.Pins
namespace Response.SATModel.EnergyBridge

theorem avg_stacked_compare_bad
    {T I : Type} [Fintype T] [Fintype I] {P : T → Type} [∀ t,Fintype (P t)]
    (raw : Probe.Law T) (matching : ∀ t,Probe.Law (P t)) (root : Probe.Law I)
    (good : T → Prop) (bill : T → ℝ) (bill0 : ∀ t,0≤bill t)
    (read : ∀ t,P t → I → ℝ) (target : T → I → ℝ)
    (read0 : ∀ t p i,0≤read t p i) (read1 : ∀ t p i,read t p i≤1)
    (target0 : ∀ t i,0≤target t i) (target1 : ∀ t i,target t i≤1)
    (hgood : ∀ t i,good t →
      |Probe.avg (matching t) (fun p => read t p i)-target t i|≤bill t) :
    |Probe.avg (stacked raw matching) (fun z => Probe.avg root (read z.1 z.2)) -
      Probe.avg raw (fun t => Probe.avg root (target t))| ≤
      Probe.avg raw bill + bad raw good := by
  rw [avg_stacked]
  apply (avg_abs_diff raw _ _).trans
  have swap_t (t : T) :
      Probe.avg (matching t) (fun p => Probe.avg root (read t p)) =
      Probe.avg root (fun i => Probe.avg (matching t) (fun p => read t p i)) := Probe.swap _ _ _
  simp_rw [swap_t]
  have h (t : T) : |Probe.avg root (fun i => Probe.avg (matching t) (fun p => read t p i)) -
      Probe.avg root (target t)| ≤ bill t + if good t then 0 else 1 := by
    refine (avg_abs_diff root _ _).trans ?_
    have he : Probe.avg root (fun i => |Probe.avg (matching t) (fun p => read t p i)-target t i|)
        ≤ Probe.avg root (fun _ => bill t + if good t then 0 else 1) := by
      apply Probe.mono
      intro i
      by_cases hg : good t
      · simpa only [ite_eq_left hg,add_zero] using hgood t i hg
      · rw [ite_eq_right hg]
        have hA : Probe.avg (matching t) (fun p => read t p i)≤1 :=
          (Probe.mono (matching t) (g := fun _ => 1) (fun p => read1 t p i)).trans_eq (Probe.avg_const _ _)
        have hB : 0≤Probe.avg (matching t) (fun p => read t p i) :=
          Probe.nonneg (matching t) (fun p => read0 t p i)
        refine (abs_le.mpr ⟨?_,?_⟩ : |Probe.avg (matching t) (fun p => read t p i)-target t i|≤1).trans ?_
        · linarith [target1 t i]
        · linarith [target0 t i]
        · linarith [bill0 t]
    rwa [Probe.avg_const] at he
  have hs := Probe.mono raw h
  rw [Probe.add,← bad_avg] at hs
  exact hs

#print axioms avg_stacked_compare_bad
end Response.SATModel.EnergyBridge
