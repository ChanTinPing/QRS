module

public import Response.SATModel.TrueRoom
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open SATSign (orbitLimits orbitScale)
variable {A : Law}

theorem on_output (ha : Alive A)
    (he : ‖spectrum A-spectrum surrogate‖ ≤ 0.00000000000002) :
    ‖vector (updateLaw A)-vector (updateLaw surrogate)‖ ≤ 0.00000000000004 := by
  refine (Packet.output_near ha surrogate_alive).trans ?_
  have hh : √(2:ℝ) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_sqrt (by norm_num)]; norm_num
  exact (mul_le_mul hh he (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem room_of_fit (ha : Alive A)
    (he : ‖spectrum A-spectrum surrogate‖ ≤ 0.00000000000002) :
    Room (updateLaw A) := by
  intro s hs
  obtain ⟨hs',hk,h₁,h₂⟩ := inward hs
  have hd : 0 ≤ (orbitScale:ℝ) := by exact_mod_cast (show 0 ≤ orbitScale by decide)
  have hu : |moment (updateLaw A) s.1 - moment (updateLaw surrogate) s.1| ≤
      0.00000000000004 * √(s.1:ℝ) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hs'.ne'
    rw [hn,← vector_coord (update_cost ha).1,← vector_coord (update_cost surrogate_alive).1,
      ← coord_sub,coord,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (by
      rw [← Real.norm_eq_abs]
      exact (lp.norm_apply_le_norm (by norm_num)
        (vector (updateLaw A)-vector (updateLaw surrogate)) _).trans (on_output ha he))
      (Real.sqrt_nonneg _)
  have hh := abs_le.mp hu
  have hr := accurate_room s.1 hk
  have hh₁ : 1 ≤ √(s.1:ℝ) := by rw [Real.one_le_sqrt];exact_mod_cast hs'
  exact ⟨hs',h₁.trans (mul_le_mul_of_nonneg_left (by linarith only [hh.1,hr.under,hh₁]) hd),
    (mul_le_mul_of_nonneg_left (by linarith only [hh.2,hr.cost,hh₁]) hd).trans h₂⟩

theorem regular_room {T : Law} (hr : Room T) : SATSign.InOrbitLimits T := by
  intro s hs
  obtain ⟨hs',h₁,h₂⟩ := hr s hs
  have hd : 0 ≤ (orbitScale:ℝ) := by exact_mod_cast (show 0 ≤ orbitScale by decide)
  have hx : (0:ℝ) ≤ 0.000000026 * √(s.1:ℝ) := by positivity
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hx) hd),
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) hd).trans h₂⟩

#print axioms room_of_fit
#print axioms regular_room
end Response.SATModel.Field.Mesh
