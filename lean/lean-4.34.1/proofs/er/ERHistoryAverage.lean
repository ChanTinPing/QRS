module

public import ERHistoryOscillation
@[expose] public section

/-! Average over independent histories before paying for the new
degree. All conditional means may differ and only their average
enters the one-colour absence factor. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n l : ℕ} {d : ℝ} {J : Type} [Fintype J]

theorem tensor_bill (ν : Probe.Law J) (i : Fin (n+1)) (f g : J → ℝ) :
    avg (tensor (fun _ : Fin (n+1) => ν))
      (fun h => f (h i) * ∏ j, g (h (i.succAbove j))) =
        avg ν f * (avg ν g)^n := by
  let e := Fin.insertNthEquiv (fun _ => J) i
  rw [avg,← Equiv.sum_comp e,Fintype.sum_prod_type]
  conv_rhs => rw [avg,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  have eq : (avg ν g)^n = ∑ h : Fin n → J, ∏ j, ν.w (h j) * g (h j) := by
    rw [← Fintype.prod_sum (fun _ : Fin n => fun p => ν.w p * g p)]
    simp [avg]
  rw [eq,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [tensor,e,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  rw [Fin.prod_univ_succAbove _ i,prod_mul_distrib]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

theorem bill_avg (H : History l) (i : Fin (n+1)) :
    avg (tensor (fun _ : Fin (n+1) => H.ν)) (fun h => bill k (H.U ∘ h) i) =
      variationFactor k 1 (spread H) * (avg H.ν (fun p => missOne k (H.U p)))^n := by
  rw [show variationFactor k 1 (spread H) =
      avg H.ν (fun p => variationFactor k 1 (deviation (H.U p))) by
    unfold variationFactor spread
    rw [Probe.scale]]
  exact tensor_bill H.ν i (fun p => variationFactor k 1 (deviation (H.U p)))
    (fun p => missOne k (H.U p))

theorem mix_read {P : ER.Law} (H : History l) (mix : Mixture H.ν H.U P) :
    avg H.ν (fun p => missOne k (H.U p)) = missOne k P := by
  have eq : avg H.ν (fun i => wild (H.U i)) = wild P := mix _ continuous_subtypeVal
  have step (Q : ER.Law) :
      missOne k Q = (1-1/(k:ℝ)) + (k:ℝ)⁻¹ * wild Q := by unfold missOne; ring
  simp only [step,Probe.add,Probe.scale,avg_const,eq]

def localSpread (hk : 2 ≤ k) (H : History l) (j : Macro.Z l) :=
  avg (tensor (fun _ : Fin j.val => H.ν)) (fun h =>
    deviation (messageLaw hk H.U (⟨j,h⟩ : Layer H.J l)))

theorem local_bound (hk : 3 ≤ k) {P : ER.Law} (H : History l) (mix : Mixture H.ν H.U P)
    (j : Macro.Z l) :
    localSpread (by omega : 2 ≤ k) H j ≤
      2 * (j.val:ℝ) * (variationFactor k 1 (spread H) * missOne k P ^ (j.val-1)) := by
  have hk' : 2 ≤ k := by omega
  rcases j with ⟨j,b⟩
  cases j with
  | zero =>
    have zero (h : Fin 0 → H.J) :
        deviation (messageLaw hk' H.U (⟨⟨0,b⟩,h⟩ : Layer H.J l)) ≤ 0 := by
      refine (deviation_le _ 1).trans ?_
      have one (u : Inputs 0) : (message hk' u).val = 1 := by
        simp [message,inputs,beta_nil hk']
      have cf : Continuous (fun t : UnitInterval => |t.val-1|) := by fun_prop
      unfold messageLaw
      rw [ProbabilityMeasure.toMeasure_map,integral_map
        (continuous_message hk' 0).measurable.aemeasurable cf.aestronglyMeasurable]
      simp [one]
    refine (Probe.mono _ zero).trans ?_
    simp
  | succ n =>
    let T := tensor (fun _ : Fin (n+1) => H.ν)
    refine le_trans (b:=avg T (fun h => 2 * ∑ i, bill k (H.U ∘ h) i)) ?_ ?_
    · exact Probe.mono T fun h => node_bound hk H.U ⟨n+1,b⟩ h n rfl
    unfold T
    rw [Probe.scale,avg_finset_sum']
    simp only [bill_avg,mix_read H mix,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.add_sub_cancel]
    exact le_of_eq (by ring)

theorem spread_next (hk : 2 ≤ k) (hd : 0 < d) (H : History l) :
    spread (deeper hk hd H) = avg (Macro.tag hd l) (localSpread hk H) := by
  change avg (grow H.ν hd l) (fun x => deviation (messageLaw hk H.U x)) = _
  rw [avg,Fintype.sum_sigma,avg]
  refine sum_congr rfl fun j _ => ?_
  rw [localSpread,avg,mul_sum]
  exact sum_congr rfl fun h _ => mul_assoc _ _ _

#print axioms local_bound
end Response.ERLower.WordKernel
