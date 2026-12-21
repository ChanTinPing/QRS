module

public import ZigzagPosMomSpend
@[expose] public section

/-! Sum the graph-level repair bound over the permutation orbit. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

variable {K r : ℕ} {T Y₀ : Finset (Label n (b+1))}

set_option maxHeartbeats 800000 in
theorem averaged_spend (h : V.card = x) (eq : V = left T ∅) (small : T ⊆ Y₀)
    (p : P ∈ parts univ (b+1) P.card) (budget : P.card + T.card ≤ K)
    (ab : ∀ σ : Perm x, LocalAbsence (b+1) ((internal (rename σ.symm P)).map (edge h))
      (fun G => ambientMass h b k f (rename σ.symm P) G/2)) :
    (∑ σ : Perm x, finiteMean (fun G => uncut b k f (rename σ.symm P) G *
      CountGate.conditional h (graphTest Y₀ (fun H => K+r < chi H)) G)) / x.factorial ≤
      2 * damageEnvelope Y₀ V (liftBlocks h P) / ((r:ℝ)+1) := by
  let e := permBridge h
  let ν (σ : Perm x) (G : Graph n) := ambientMass h b k f (rename σ.symm P) G/2
  let B (σ : Perm x) := meanDamage Y₀ (internal (liftBlocks h (rename σ.symm P))) (ν σ)
  let C (τ : Equiv.Perm V) := meanDamage Y₀ (internal (rename τ.symm (liftBlocks h P))) (ν (e.symm τ))
  have dom (τ : Equiv.Perm V) : LocalAbsence (b+1) (internal (rename τ.symm (liftBlocks h P)))
      (ν (e.symm τ)) := by
    obtain ⟨σ,rfl⟩ := e.surjective τ
    rw [Equiv.symm_apply_apply]
    change LocalAbsence (b+1) (internal (rename (permBridge h σ).symm (liftBlocks h P))) (ν σ)
    rw [← lift_rename,lift_internal]
    exact ab σ
  have env : (∑ σ, B σ) / x.factorial ≤ damageEnvelope Y₀ V (liftBlocks h P) := by
    have sum := Fintype.sum_equiv e B C (fun σ => by
      unfold C B
      rw [Equiv.symm_apply_apply,lift_rename])
    rw [sum]
    have c := meanDamage_local_placement Y₀ V (liftBlocks h P) (fun τ => ν (e.symm τ)) dom
    rw [h] at c
    exact c
  have step : (∑ σ : Perm x, finiteMean (fun G => uncut b k f (rename σ.symm P) G *
      CountGate.conditional h (graphTest Y₀ (fun H => K+r < chi H)) G)) ≤
      ∑ σ, 2 * B σ / ((r:ℝ)+1) := by
    refine sum_le_sum fun σ _ => ?_
    have card := rename_card _ P σ.symm
    have part : rename σ.symm P ∈ parts univ (b+1) (rename σ.symm P).card := by
      rw [card]
      exact Slots.legal _ p
    exact spend h eq small part (by rw [card];exact budget) (ab σ)
  refine (div_le_div_of_nonneg_right step (by positivity)).trans ?_
  rw [← sum_div,← mul_sum,div_right_comm, mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left env (by norm_num)) (by positivity)

#print axioms averaged_spend

end CountGate

end Response.Zigzag.Replica.FibreRepair
