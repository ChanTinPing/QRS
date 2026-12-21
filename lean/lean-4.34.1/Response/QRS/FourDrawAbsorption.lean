module

public import Response.QRS.FourDraw
@[expose] public section

/-! Local four-draw witness for a positively weighted absorbing table.
The assumptions are the output laws of the table on uniform and point mass
inputs. This is separate from proving the critical-tree stationary equation. -/

namespace Response.QRS.FourDraw
open Finset

variable {A : Type*} [Fintype A] [Nonempty A]

noncomputable def penalty (q : A → ℝ) : ℝ :=
  chi q * ((1 - 1/(Fintype.card A : ℝ)) - chi q)

omit [Nonempty A] in
theorem chi_eq_sum (q : A → ℝ) (hq : ∑ x, q x = 1) :
    chi q = ∑ x, q x * (1-q x) := by
  simp only [chi, mul_sub, mul_one, sum_sub_distrib, hq, pow_two]

theorem penalty_pos {q : A → ℝ} (hq : ∑ x, q x = 1)
    (h0 : ∀ x, 0 ≤ q x) (h1 : ∀ x, q x ≤ 1)
    (hInt : ∃ x, 0 < q x ∧ q x < 1)
    (hNu : ∃ x, q x ≠ 1/(Fintype.card A : ℝ)) : 0 < penalty q := by
  obtain ⟨a,ha,hb⟩ := hInt
  have hχ : 0 < chi q := by
    rw [chi_eq_sum q hq]
    exact (mul_pos ha (sub_pos.mpr hb)).trans_le
      (Finset.single_le_sum (fun x _ => mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x)))
        (mem_univ a))
  have hgap : chi q < (1 - 1/(Fintype.card A : ℝ)) := by
    refine lt_of_le_of_ne (chi_le_uniform _ hq) ?_
    intro he
    obtain ⟨x,hx⟩ := hNu
    exact hx ((chi_eq_uniform_iff _ hq).mp he x)
  exact mul_pos hχ (sub_pos.mpr hgap)

section
variable [DecidableEq A]

noncomputable def postAtAbsorber (a : A) (x : A) : ℝ :=
  ((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)^2 +
    if x=a then 1/(Fintype.card A : ℝ) else 0

theorem postAtAbsorber_sum (a : A) : ∑ x, postAtAbsorber a x = 1 := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [postAtAbsorber, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true]
  field_simp
  ring

/-- A Latin absorbing table on two uniform inputs has this nonuniform
interior output. Its contribution to the fourth-degree penalty is positive. -/
theorem absorber_penalty_pos [Nontrivial A] (a : A) :
    0 < penalty (postAtAbsorber a) := by
  have hn : (1:ℝ) < Fintype.card A := by exact_mod_cast Fintype.one_lt_card
  have hp : (0:ℝ) < Fintype.card A := by linarith
  have hpos : (0:ℝ) < ((Fintype.card A : ℝ)-1)/(Fintype.card A : ℝ)^2 :=
    div_pos (sub_pos.mpr hn) (sq_pos_of_pos hp)
  have hu : ∀ x, 0 < postAtAbsorber a x := by
    intro x
    unfold postAtAbsorber
    split
    · exact add_pos hpos (one_div_pos.mpr hp)
    · rwa [add_zero]
  have hs (x : A) : postAtAbsorber a x < 1 := by
    obtain ⟨y,hy⟩ := exists_ne x
    have hsum := postAtAbsorber_sum a
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({x,y} : Finset A) ⊆ univ by simp) (fun i _ _ => (hu i).le)
    rw [Finset.sum_pair hy.symm,hsum] at h
    linarith [hu y]
  have hn0 : postAtAbsorber a a ≠ 1/(Fintype.card A : ℝ) := by
    unfold postAtAbsorber
    simp only [ite_true]
    intro eq
    linarith
  exact penalty_pos (postAtAbsorber_sum a) (fun x => (hu x).le)
    (fun x => (hs x).le) ⟨a,hu a,hs a⟩ ⟨a,hn0⟩

end

/-- A quadratic defect applied to a penalty, under a single table. The
negative three terms vanish when the corresponding outputs are uniform
or point masses. Each case will be checked by the caller's table law. -/
noncomputable def quadraticPenalty (T : (A → ℝ) → (A → ℝ) → (A → ℝ))
    (u : A → ℝ) (e : A → A → ℝ) : ℝ :=
    penalty (T u u) - ∑ x, u x * penalty (T u (e x)) -
    (∑ x, u x * penalty (T (e x) u)) +
      ∑ x, ∑ y, u x * u y * penalty (T (e x) (e y))

omit [Nonempty A] in
theorem quadraticPenalty_vanish_cross (T : (A → ℝ) → (A → ℝ) → (A → ℝ))
    (u : A → ℝ) (e : A → A → ℝ)
    (hl : ∀ x, penalty (T u (e x)) = 0)
    (hr : ∀ x, penalty (T (e x) u) = 0)
    (hb : ∀ x y, penalty (T (e x) (e y)) = 0) :
    quadraticPenalty T u e = penalty (T u u) := by
  simp only [quadraticPenalty, hl, hr, hb, mul_zero, sum_const_zero, sub_zero, add_zero]


section
variable [DecidableEq A] [Nontrivial A]

noncomputable def uvec (_ : A) : ℝ := 1/(Fintype.card A : ℝ)

noncomputable def point (a x : A) : ℝ := if x=a then 1 else 0

omit [DecidableEq A] [Nontrivial A] in
theorem penalty_uvec : penalty (@uvec A _) = 0 := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ x : A, uvec x = 1 := by
    simp only [uvec,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have h := (chi_eq_uniform_iff uvec hsum).2 (fun _ => rfl)
  simp only [penalty,h,sub_self,mul_zero]

omit [Nonempty A] [Nontrivial A] in
theorem penalty_point (a : A) : penalty (point a) = 0 := by
  have h : chi (point a) = 0 := by
    classical
    simp only [chi,point]
    simp [apply_ite (fun x : ℝ => x^2)]
  rw [penalty,h,zero_mul]

def IsFlat (q : A → ℝ) : Prop := q = uvec ∨ ∃ a, q = point a

omit [Nontrivial A] in
theorem IsFlat.penalty_zero {q : A → ℝ} (h : IsFlat q) : penalty q = 0 := by
  rcases h with rfl | ⟨a,rfl⟩
  · exact penalty_uvec
  · exact penalty_point a

/-- The dynamic use of this test needs a stationary equation. Given
the local table laws, the weighted fourth-degree term is zero exactly
when no absorbing table has positive weight. -/
theorem penalty_detect {J : Type*} [Fintype J]
    (T : J → (A → ℝ) → (A → ℝ) → (A → ℝ)) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hl : ∀ j x, IsFlat (T j uvec (point x)))
    (hr : ∀ j x, IsFlat (T j (point x) uvec))
    (hb : ∀ j x y, IsFlat (T j (point x) (point y)))
    (hT : ∀ j, T j uvec uvec = uvec ∨ ∃ a, T j uvec uvec = postAtAbsorber a) :
    (∑ j, w j * quadraticPenalty (T j) uvec point) = 0 ↔
      ∀ j, 0 < w j → T j uvec uvec = uvec := by
  have he j : quadraticPenalty (T j) uvec point = penalty (T j uvec uvec) :=
    quadraticPenalty_vanish_cross _ _ _ (fun x => (hl j x).penalty_zero)
      (fun x => (hr j x).penalty_zero) (fun x y => (hb j x y).penalty_zero)
  simp only [he]
  have hP j : 0 ≤ penalty (T j uvec uvec) := by
    rcases hT j with h | ⟨a,h⟩
    · rw [h,penalty_uvec]
    · rw [h]
      exact (absorber_penalty_pos a).le
  constructor
  · intro hz j hj
    have hpt := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hP i))).mp
      hz j (mem_univ j)
    rcases hT j with h | ⟨a,h⟩
    · exact h
    · have e := (mul_eq_zero.mp hpt).resolve_left hj.ne'
      rw [h] at e
      exact ((absorber_penalty_pos a).ne' e).elim
  · intro h
    have hz j : w j * penalty (T j uvec uvec) = 0 := by
      rcases (hw j).eq_or_lt with e | hj
      · rw [←e,zero_mul]
      · rw [h j hj,penalty_uvec,mul_zero]
    simp only [hz,sum_const_zero]

end

end Response.QRS.FourDraw
