module

public import Response.SATSign.Stencils
@[expose] public section

namespace Response.SATSign
open Finset Response.ER

theorem stencilCheck_at {h : ℕ} (hh : 1≤h) (hH : h≤1593) : stencilCheck h = true := by
  apply (List.all_eq_true.mp orbitStencil_check) h
  rw [List.mem_range']
  exact ⟨h-1,by omega,by omega⟩

theorem stencil_valid_at {h : ℕ} (hh : 1≤h) (hH : h≤1593) : stencilValid h = true :=
  (Bool.and_eq_true_iff.mp (stencilCheck_at hh hH)).1

private theorem floor_sub_gap {K d : ℝ} (hk : 0 < K) :
    0 ≤ d - (⌊K*d⌋:ℝ)/K ∧ d - (⌊K*d⌋:ℝ)/K < 1/K := by
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hk).mpr (by simpa [mul_comm] using Int.floor_le (K*d)))
  · apply (lt_div_iff₀ hk).mpr
    have h := Int.lt_floor_add_one (K*d)
    rw [sub_mul,div_mul_cancel₀ _ hk.ne']
    linarith [mul_comm d K]

set_option maxRecDepth 4096 in
theorem InterpolationCell.weight_floor (e : InterpolationCell) (i : Fin 7) :
    0 ≤ (intNodeWeight 6 e.nodes e.place i:ℝ) - (e.weight i:ℝ)/2^448 ∧
    (intNodeWeight 6 e.nodes e.place i:ℝ) - (e.weight i:ℝ)/2^448 < 1/2^448 := by
  unfold InterpolationCell.weight
  rw [← Rat.floor_cast (α:=ℝ)]
  push_cast
  exact floor_sub_gap (pow_pos (by norm_num : (0:ℝ) < 2) _)

set_option maxRecDepth 4096 in
theorem InterpolationCell.remainder_ceil (e : InterpolationCell) :
    (intNodeRemainder 6 e.nodes e.place e.smallest e.smallMoment:ℝ) ≤
      (e.remainder:ℝ)/2^448 := by
  unfold InterpolationCell.remainder
  rw [← Rat.ceil_cast (α := ℝ)]
  push_cast
  have hk : (0:ℝ) < 2^448 := by positivity
  have h := Int.le_ceil ((2:ℝ)^448*(intNodeRemainder 6 e.nodes e.place e.smallest e.smallMoment:ℝ))
  exact (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using h)

/-- Exact equality at stored orders; at every other order the two independent
draws really satisfy the six-point enclosure used by the integer builder. -/
theorem orbitStencil_semantics {h : ℕ} (hh : 1≤h) (hH : h≤1593) (ρ : Law) :
    match orbitStencil h with
    | .inl i => lawMoment ρ orderArray[i]! = lawMoment ρ h
    | .inr e =>
        |(lawMoment ρ h)^2 -
         ∑ i ∈ univ.erase e.place, (lawMoment ρ (e.nodes i).toNat)^2*(intNodeWeight 6 e.nodes e.place i:ℝ)| ≤
         (lawMoment ρ e.smallMoment)^2 * ((e.remainder:ℝ)/2^448) := by
  have hv := stencil_valid_at hh hH
  cases he : orbitStencil h with
  | inl i =>
    simp [stencilValid,he] at hv
    change lawMoment ρ orderArray[i]! = lawMoment ρ h
    rw [hv.2]
  | inr e =>
    simp only [stencilValid,he,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at hv
    obtain ⟨⟨_,_,hab,ht⟩,hs⟩ := hv
    have hm (i : Fin 7) : (e.smallest:ℤ) ≤ e.nodes i :=
      (hs i (List.mem_finRange i)).1
    have hn (i : Fin 7) : 0 ≤ e.nodes i := (Int.natCast_nonneg e.smallest).trans (hm i)
    have hm' : StrictMono e.nodes := by
      intro i j hij
      exact (hs i (List.mem_finRange i)).2 j (List.mem_finRange j) hij
    have hcore := intNode_mellin_six e.smallest e.smallMoment hab ρ e.nodes hm' e.place hm hn
    rw [ht,Int.cast_natCast,pairMellin_nat] at hcore
    exact hcore.trans (mul_le_mul_of_nonneg_left (e.remainder_ceil) (sq_nonneg _))

set_option maxRecDepth 4096 in
/-- Separate derivative cost and lost fractions of signed weights. No rounding
error gets multiplied by the maximum absolute interpolator weight. -/
theorem InterpolationCell.rounded_error (e : InterpolationCell) (ρ : Law) (h : ℕ)
    (hExact : |(lawMoment ρ h)^2 -
         ∑ i ∈ univ.erase e.place, (lawMoment ρ (e.nodes i).toNat)^2 *
           (intNodeWeight 6 e.nodes e.place i:ℝ)| ≤
         (lawMoment ρ e.smallMoment)^2 * ((e.remainder:ℝ)/2^448)) :
    |(lawMoment ρ h)^2 -
         ∑ i ∈ univ.erase e.place, (lawMoment ρ (e.nodes i).toNat)^2 *
           ((e.weight i:ℝ)/2^448)| ≤
         (lawMoment ρ e.smallMoment)^2 * ((e.remainder:ℝ)/2^448) +
         ∑ i ∈ univ.erase e.place, (lawMoment ρ (e.nodes i).toNat)^2 / 2^448 := by
  let S := univ.erase e.place
  let c := fun i => (lawMoment ρ (e.nodes i).toNat)^2
  let W := fun i => (intNodeWeight 6 e.nodes e.place i:ℝ)
  let V := fun i => (e.weight i:ℝ)/2^448
  change |(lawMoment ρ h)^2-∑ i ∈ S,c i*V i| ≤ _ + ∑ i ∈ S,c i/2^448
  have hi (i) := e.weight_floor i
  have hS : |∑ i ∈ S,c i*(W i-V i)| ≤ ∑ i ∈ S,c i/2^448 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (hi i).1]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hi i).2.le (sq_nonneg (lawMoment ρ (e.nodes i).toNat))
  have hk :
      (lawMoment ρ h)^2-∑ i ∈ S,c i*V i =
        ((lawMoment ρ h)^2-∑ i ∈ S,c i*W i)+(∑ i ∈ S,c i*(W i-V i)) := by
    simp only [mul_sub,sum_sub_distrib]
    ring
  rw [hk]
  exact (abs_add_le _ _).trans (add_le_add hExact hS)

end Response.SATSign
