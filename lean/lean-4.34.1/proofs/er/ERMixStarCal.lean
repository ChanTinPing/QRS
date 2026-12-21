module

public import ERMixStarBounds
@[expose] public section

/-! Colour symmetry is used only for the priors. Conditional averaging
over the reports is separate and follows from exact calibration. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (G : Chart.Grid k) (d : ℝ)

include hk in
theorem prior_alloc (ps : List (Channel.Letter k))
    (symm : ∀ p ∈ ps, ∀ a b, (p : Channel.Letter k).p a = p.p b) (a : Fin k) :
    Channel.E ps (allocation a) = Channel.Z ps / k := by
  have eq (b : Fin k) : Channel.E ps (allocation b) = Channel.E ps (allocation a) := by
    let e := Equiv.swap b a
    have h := colour_permutation_E ps e (fun t ht i => symm t ht _ _) (allocation (e b))
    have g (w : State k) : allocation (e b) (w.map e.toEmbedding) = allocation b w := by
      have he : e b ∈ w.map e.toEmbedding ↔ b ∈ w := by simp
      simp only [allocation,he,card_map]
    simp_rw [g] at h
    rw [show e b = a by simp [e]] at h
    exact h
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [← alloc_total,eq_div_iff hn]
  conv_rhs => arg 2; ext b; rw [eq b]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem prior_alloc_avg {n : ℕ} (a : Fin k) (j : Fin n → G.D) :
    avg (tensor (fun i => G.v (j i))) (fun x => Channel.E (word G.post x) (allocation a)) =
      Channel.Z (word (G.pre hk) j) / k := by
  refine (tensor_channel_mean (fun i => G.v (j i)) (fun _ => G.post) (allocation a)).trans ?_
  simp_rw [G.mean hk]
  refine prior_alloc hk (word (G.pre hk) j) ?_ a
  intro p hp b c
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  subst p
  rfl

theorem iid_conditional {n : ℕ} (f : (Fin n → G.D × G.X) → ℝ) :
    avg (iid G.joint (Fin n)) f = avg (iid G.u (Fin n))
      (fun j => avg (tensor (fun i => G.v (j i))) (fun x => f (fun i => (j i,x i)))) :=
  conditional_tensor (fun _ => G.u) (fun _ => G.v) f

theorem E_Ta_test (a : Fin k) (g : ℝ → ℝ) :
    E G d (fun s => Ta hk G a s * g (Z₀ hk G s)) =
      E G d (fun s => g (Z₀ hk G s)) / k := by
  rw [← E_div]
  refine tsum_congr fun n => congrArg (poissonMass d n * ·) ?_
  rw [iid_conditional,iid_conditional]
  refine sum_congr rfl fun j _ => congrArg ((iid G.u (Fin n)).w j * ·) ?_
  let z := Channel.Z (word (G.pre hk) j)
  let m := tensor (fun i => G.v (j i))
  change avg m (fun x => Channel.E (word G.post x) (allocation a) / z * g z) =
    avg m (fun _ => g z / k)
  have hz : 0 < z := by
    let a : Fin k := ⟨0,by omega⟩
    apply (pow_pos (by norm_num : (0:ℝ) < 1/2) _).trans_le
    refine fixed_colour_floor (1/2) (by norm_num) (word (G.pre hk) j) a ?_
    intro p hp
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
    subst p
    have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
    have h := (div_le_div_of_nonneg_right (sub_le_self (1:ℝ) (G.base (j i)).property.1)
      (Nat.cast_nonneg k)).trans (one_div_le_one_div_of_le (by norm_num) kp)
    change 1/2 ≤ 1-(1-(G.base (j i)).val)/(k:ℝ)
    linarith
  simp only [m,avg_const,div_eq_mul_inv,scale_right,prior_alloc_avg hk]
  change z / k * z⁻¹ * g z = g z * _
  rw [div_eq_mul_inv,mul_right_comm z,mul_inv_cancel₀ hz.ne',one_mul,mul_comm]

variable {d}

theorem E_Ta (hd : 0 ≤ d) (a : Fin k) : E G d (Ta hk G a) = 1/(k:ℝ) := by
  simpa only [mul_one,E_const G hd] using E_Ta_test hk G d a (fun _ => 1)

theorem E_Ta_log (d : ℝ) (a : Fin k) :
    E G d (fun s => Ta hk G a s * (-Real.log (Z₀ hk G s))) = C hk G d / k :=
  E_Ta_test hk G d a (fun t => -Real.log t)

#print axioms E_Ta
#print axioms E_Ta_log
end Response.ERLower.Mixed
