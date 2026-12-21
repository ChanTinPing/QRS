module

public import SATTaggedEdge
@[expose] public section

/-! The accepted intervals form a path from the root tangent to 1.
The certificate does not require knots to be equally spaced. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

def path (N S m t : Nat) (U K : List Nat) : Knot → List Knot → Bool
  | x, [] => (x.i == N) && decide (x.pos ≤ x.neg+t)
  | x, y::T => edge N S m t U K x y && path N S m t U K y T

def Knot.bounds (N H : Nat) (x : Knot) := decide (0 < x.i ∧ x.i ≤ N ∧ x.h ≤ H)

theorem edge_mix {x y z : ℝ} (hx : 0 < x) (h₁ : x ≤ z) (h₂ : z ≤ y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ z^2=a*x^2+b*y^2 := by
  rcases (h₁.trans h₂).eq_or_lt with h|h
  · refine ⟨1,0,zero_le_one,le_rfl,by norm_num,?_⟩
    rw [le_antisymm h₁ (h₂.trans_eq h.symm)]
    ring
  have hd : 0 < y^2-x^2 := sub_pos.2 (pow_lt_pow_left₀ h hx.le (by decide))
  refine ⟨(y^2-z^2)/(y^2-x^2),(z^2-x^2)/(y^2-x^2),
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (hx.le.trans h₁) h₂ 2)) hd.le,
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hx.le h₁ 2)) hd.le,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

def covered (E : ℝ → ℝ → ℝ) (N S : Nat) (x : Knot) :=
  ∀ w ∈ Icc (0:ℝ) 1, -allowance S x.pos x.neg ≤ node E (x.xx N) w (x.zz S)

theorem path_sound {N S D Q r m t H : Nat} {x : Knot} {T : List Knot} {U V K A B C : List Nat}
    (hN : 0 < N) (hS : 0 < S) (hQ : 0 < Q)
    (hl : U.length = V.length) (hB : B.length = r) (hm : D*fractionSum 2 B ≤ Q*m)
    (hp : path N S m t U K x T = true)
    (hd : ∀ k ∈ x::T, Knot.bounds N H k = true)
    (hc : ∀ k ∈ x::T, covered (bundle S D Q r U V K A B C) N S k)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hx : x.xx N ≤ z) :
    ∃ L ∈ Icc (0:ℝ) ((H:ℝ)/S), ∀ w ∈ Icc (0:ℝ) 1,
      -(t:ℝ)/S ≤ node (bundle S D Q r U V K A B C) z w L := by
  induction T generalizing x with
  | nil =>
    simp only [path,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
    have h₀ := hd x (by simp)
    simp only [Knot.bounds,decide_eq_true_eq] at h₀
    have he : x.xx N = 1 := by rw [Knot.xx,hp.1,div_self (by positivity)]
    have hz₁ := le_antisymm hx (hz.2.trans_eq he.symm)
    refine ⟨x.zz S,⟨by unfold Knot.zz; positivity,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h₀.2.2) (by positivity)⟩,?_⟩
    intro w hw
    rw [← hz₁]
    refine le_trans ?_ (hc x (by simp) w hw)
    have ht := Nat.cast_le (α:=ℝ) |>.mpr hp.2
    rw [Nat.cast_add] at ht
    rw [allowance]
    field_simp
    linarith only [ht]
  | cons y T ih =>
    simp only [path,Bool.and_eq_true] at hp
    rcases le_total z (y.xx N) with h|h
    · have hu := hd x (by simp)
      have hv := hd y (by simp)
      simp only [Knot.bounds,decide_eq_true_eq] at hu hv
      have hx' : 0 < x.xx N := div_pos (Nat.cast_pos.mpr hu.1) (by positivity)
      obtain ⟨a,b,ha,hb,hab,he⟩ := edge_mix hx' hx h
      refine ⟨a*x.zz S+b*y.zz S,⟨by unfold Knot.zz; positivity,?_⟩,?_⟩
      · have h1 : x.zz S ≤ (H:ℝ)/S := div_le_div_of_nonneg_right
          (Nat.cast_le.mpr hu.2.2) (by positivity)
        have h2 : y.zz S ≤ (H:ℝ)/S := div_le_div_of_nonneg_right
          (Nat.cast_le.mpr hv.2.2) (by positivity)
        have hw := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        rwa [← add_mul,hab,one_mul] at hw
      intro w hw
      exact edge_sound hN hS hQ hl hB hm hu.1 hv.2.1 hp.1 hw (hx'.trans_le hx)
        ha hb hab he (hc x (by simp) w hw) (hc y (by simp) w hw)
    exact ih hp.2 (fun k hk => hd k (List.mem_cons_of_mem _ hk))
      (fun k hk => hc k (List.mem_cons_of_mem _ hk)) h

#print axioms path_sound
end Response.SATSign.Tagged.Packing
