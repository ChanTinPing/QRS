module

public import RegularPlantedTemplates
public import RegularStarTrace
@[expose] public section

/-! The port marginals of the single and double star laws identify the
kernels in the actual histogram-tilted matching limit. -/
open Finset Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked

variable {k n : ℕ} (p : ℝ)

def replicaPort (x : Star k (n+1) × Star k (n+1)) (i : Fin (n+1)) : Port k × Port k :=
  (portPair x.1 i, portPair x.2 i)

def replicaRev (a : Port k × Port k) : Port k × Port k :=
  (a.1.swap, a.2.swap)

def replicaHead (p : ℝ) (n : ℕ) (a : Port k × Port k) : ℝ :=
  headTable p n a.1.1 a.1.2 * headTable p n a.2.1 a.2.2

theorem star_port_mass (a : Port k) :
    (∑ z : Star k (n+1), starLaw p z * letterCounts portPair z a) =
      ((n+1:ℕ):ℝ) * headTable p n a.1 a.2 := by
  simp only [letterCounts, hist_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp_rw [selected_site p _ a.1 a.2]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

theorem star_hport (g : FixedInput (Fin k) n p) (w : Star k (n+1)) (i : Fin (n+1)) :
    (∑ z : Star k (n+1), starLaw p z * letterCounts portPair z ((portPair w i).swap)) =
      ((n+1:ℕ):ℝ) * headTable p n (portPair w i).1 (portPair w i).2 := by
  rw [star_port_mass, Prod.fst_swap, Prod.snd_swap, head_reversal g.equation g.norm]

private theorem replica_selected_site (a b : Port k) (i : Fin (n+1)) :
    (∑ z : Star k (n+1) × Star k (n+1),
      if replicaPort z i = (a,b) then replica (starLaw p) z else 0) =
      headTable p n a.1 a.2 * headTable p n b.1 b.2 := by
  rw [Fintype.sum_prod_type, ← selected_site p i a.1 a.2, ← selected_site p i b.1 b.2, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [replicaPort, Prod.mk.injEq, replica]
  by_cases ha : portPair x i = a <;> by_cases hb : portPair y i = b <;> simp [ha, hb]

theorem replica_port_mass (a : Port k × Port k) :
    (∑ z : Star k (n+1) × Star k (n+1), replica (starLaw p) z * letterCounts replicaPort z a) =
      ((n+1:ℕ):ℝ) * replicaHead p n a := by
  simp only [letterCounts, hist_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  obtain ⟨a,b⟩ := a
  simp_rw [replica_selected_site p a b]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rfl

theorem replica_hport (g : FixedInput (Fin k) n p)
    (w : Star k (n+1) × Star k (n+1)) (i : Fin (n+1)) :
    (∑ z : Star k (n+1) × Star k (n+1),
      replica (starLaw p) z * letterCounts replicaPort z (replicaRev (replicaPort w i))) =
      ((n+1:ℕ):ℝ) * replicaHead p n (replicaPort w i) := by
  rw [replica_port_mass]
  unfold replicaHead replicaRev
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← head_reversal g.equation g.norm (replicaPort w i).1.1 (replicaPort w i).1.2,
    ← head_reversal g.equation g.norm (replicaPort w i).2.1 (replicaPort w i).2.2]

theorem star_kernel_eq :
    kernel (n+1) Prod.swap portPair (fun a : Port k => headTable p n a.1 a.2) = starKernel p k n :=
  rfl

theorem replica_kernel_eq :
    kernel (n+1) replicaRev replicaPort (replicaHead (k:=k) p n) = replicaKernel (starKernel p k n) := by
  funext i j x y
  simp only [kernel, replicaRev, replicaPort, Prod.mk.injEq, replicaKernel, starKernel, Marked.charge]
  by_cases ha : portPair y.1 j = (portPair x.1 i).swap <;>
    by_cases hb : portPair y.2 j = (portPair x.2 i).swap <;> simp [ha, hb]
  let D : ℝ := (n:ℝ)+1
  have hD : D ≠ 0 := by unfold D; positivity
  let u := headTable p n (portPair x.1 i).1 (portPair x.1 i).2
  let v := headTable p n (portPair x.2 i).1 (portPair x.2 i).2
  change (u*v)⁻¹ / D = D * (u⁻¹ / D * (v⁻¹ / D))
  calc
    _ = u⁻¹ * v⁻¹ * D⁻¹ := by rw [mul_inv_rev, div_eq_mul_inv, mul_comm v⁻¹ u⁻¹]
    _ = u⁻¹ * v⁻¹ * D⁻¹ * (D * D⁻¹) := by rw [mul_inv_cancel₀ hD, mul_one]
    _ = _ := by simp only [div_eq_mul_inv]; ring

end Response.Regular.PairingLimit.Planted
