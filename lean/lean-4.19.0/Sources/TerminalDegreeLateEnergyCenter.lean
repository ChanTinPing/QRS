module

public import TerminalDegreeLateEnergyPredictor
public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalGenerator
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology
noncomputable section

def terminalVectorMean {V : Type*} [Fintype V] (f : V→ℝ) :=
  (∑ v,f v)/(Fintype.card V:ℝ)

def terminalVectorEnergy {V : Type*} [Fintype V] (f : V→ℝ) :=
  ∑ v,(f v-terminalVectorMean f)^2

theorem terminal_vector_energy_minimum {V : Type*} [Fintype V] [Nonempty V] (f : V→ℝ) (u : ℝ) :
    (∑ v,(f v-u)^2)=terminalVectorEnergy f+(Fintype.card V:ℝ)*(terminalVectorMean f-u)^2 := by
  have hN : 0<(Fintype.card V:ℝ) := by positivity
  have h0 : ∑ v,(f v-terminalVectorMean f)=0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold terminalVectorMean
    field_simp [hN.ne']
    simp
  unfold terminalVectorEnergy
  calc
    _ = ∑ v,((f v-terminalVectorMean f)^2+
        (2*(terminalVectorMean f-u))*(f v-terminalVectorMean f)+(terminalVectorMean f-u)^2) := by
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by
      simp [sum_add_distrib,←mul_sum,h0,nsmul_eq_mul]

theorem terminal_vector_energy_of_predictor {V : Type*} [Fintype V] [Nonempty V] (D Q : V→ℝ) :
    terminalVectorEnergy D≤2*terminalVectorEnergy Q+2*∑ v,(D v-Q v)^2 := by
  have hL : terminalVectorEnergy D≤∑ v,(D v-terminalVectorMean Q)^2 := by
    rw [terminal_vector_energy_minimum D]
    exact le_add_of_nonneg_right (by positivity)
  refine hL.trans ?_
  unfold terminalVectorEnergy
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun v _=>by nlinarith only [sq_nonneg (D v-Q v-(Q v-terminalVectorMean Q))])

theorem terminal_vector_energy_nonneg {V : Type*} [Fintype V] (D : V→ℝ) :
    0≤terminalVectorEnergy D := by unfold terminalVectorEnergy; positivity

theorem terminal_energy_real_host (n : ℕ) (z : OriginalRank n) :
    nativeActualTerminalEnergy n z=
      terminalVectorEnergy (fun v=>degreeReal (terminalSampleHost n z) v) := by
  have hm := native_host_mean_is_mean_degree (terminalSampleHost n z)
  change (euclid (fun x=>degreeReal (terminalSampleHost n z) x-FixedRawHostWindow.mean (terminalSampleHost n z)))^2=_
  unfold euclid terminalVectorEnergy terminalVectorMean
  rw [Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _)),hm]

#print axioms terminal_vector_energy_of_predictor
#print axioms terminal_energy_real_host
end
end JSP960.TerminalDegreeAdaptive
