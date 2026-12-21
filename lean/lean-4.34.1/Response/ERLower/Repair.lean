module

public import Response.ER.Consequences
@[expose] public section

open Finset Real Filter Equiv Response.ER Response.ER.Profile Response.Regular
open scoped Topology Classical
noncomputable section

namespace Response.ERLower

/-- Actual subexponential repair probability on one prescribed degree sequence.
This is the output needed from the posterior proof before the ordinary graph transfer. -/
def RepairProfiles (k : ℕ) (d : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ [Nontrivial (Fin n)],
    ∃ (m r K : ℕ) (w : Slots m → Fin n) (h : Fin n → Fin K)
      (val : Fin K → ℕ) (p : Probe.Law (Fin K)),
      |(m : ℝ) - d/2*n| ≤ η*n ∧ (r : ℝ) ≤ η*n ∧
      Function.Injective val ∧ histogram w = val ∘ h ∧ Typical (Fin n) p (histogram h) ∧
      n * penalty d p val + K * log ((n : ℝ)+1) ≤ n*η ∧
      exp (-(n * η)) ≤ mean (permWeight m) (fun e => possible k r (w ∘ e))

/-- A rescaled event indicator is sufficient for the existing PairCounts interface.
No planted unit-weight warning count is introduced. -/
theorem RepairProfiles.pair {k : ℕ} {d : ℝ} (h : RepairProfiles k d) :
    PairCounts k d := by
  intro η hη
  filter_upwards [h η hη] with n hn
  intro inst
  obtain ⟨m,r,K,w,a,val,p,hm,hr,hval,hw,hp,hcost,hprob⟩ := hn
  let b : Perm (Slots m) → ℝ := fun e => possible k r (w ∘ e)
  let s : ℝ := n * score k d
  let Z : Perm (Slots m) → ℝ := fun e => exp s * b e
  refine ⟨m,r,K,w,a,val,p,Z,hm,hr,hval,hw,hp,hcost,?_,?_,?_⟩
  · intro e he
    by_contra hn
    have hb : b e = 0 := by simp [b,possible,hn]
    exact he (by simp [Z,hb])
  · have hmean : mean (permWeight m) Z = exp s * mean (permWeight m) b := by
      simp only [mean,Z,Finset.mul_sum]
      apply sum_congr rfl
      intro e _
      ring
    rw [hmean]
    calc
      _ = exp s * exp (-(n * η)) := by rw [← exp_add] <;> rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hprob (exp_pos s).le
  · have hpoint (e : Perm (Slots m)) : Z e ^ 2 ≤ exp s ^ 2 := by
      simp only [Z,b,possible]
      split <;> simp [sq_nonneg]
    have hsec : second (permWeight m) Z ≤ exp s ^ 2 := by
      unfold second
      calc
        _ ≤ ∑ e : Perm (Slots m), permWeight m e * exp s ^ 2 :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hpoint e) ((Probe.uniform _).nonneg e)
        _ = exp s ^ 2 := by rw [← sum_mul,permWeight,(Probe.uniform _).total,one_mul]
    have hscale : exp s ≤ exp (n * score k d + n*η) := by
      apply exp_le_exp.mpr
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hη.le)
    calc
      second (permWeight m) Z ≤ exp s ^ 2 := hsec
      _ ≤ exp (n * score k d + n*η)^2 := pow_le_pow_left₀ (exp_pos s).le hscale 2
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sqrt_nonneg _))

/-- A posterior proof need only establish actual repair, with the prescribed
histogram cost. This gives exactly both strict sides and both graph models. -/
theorem consequences_of_repair
    (h : ∀ᶠ k : ℕ in atTop, ∀ d ∈ Set.Icc (left k) (right k),
      0 < score k d → RepairProfiles k d) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop, fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k, location d k) := by
  apply consequences
  filter_upwards [h] with k hk
  exact fun d hd hs => (hk d hd hs).pair

end Response.ERLower

#print axioms Response.ERLower.RepairProfiles.pair
#print axioms Response.ERLower.consequences_of_repair
