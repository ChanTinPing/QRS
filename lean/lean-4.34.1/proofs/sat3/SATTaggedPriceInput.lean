module

public import SATTaggedHorner
@[expose] public section

/-! Directed endpoint arithmetic. Positive and negative parts of the
price polynomial are rounded separately; the knot allowance may have
either sign, hence the two nonnegative fields pos and neg. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing

def signed (S : Nat) (U V : List Nat) (t : ℝ) :=
  (evalAt t U - evalAt t V)/S

def allowance (S pos neg : Nat) : ℝ :=
  ((pos:ℝ) - neg)/S

def pretest (N S L : Nat) (U V K : List Nat)
    (i h a p q pos neg c : Nat) : Bool :=
  let n := N*N
  let z := n-i*i
  decide (a+h*i*i+(run true n z V + neg+c)*n ≤
      (run false n z U + pos)*n+i*S*N) &&
  decide (p ≤ run false n z (0::K)) &&
  decide (z*z*S ≤ q*n*n) &&
  decide (2*h+10*L ≤ 8*n*c)

theorem pretest_sound {N S L i h a p q pos neg c : Nat} {U V K : List Nat}
    (hN : 0 < N) (hS : 0 < S) (hi : i ≤ N)
    (ht : pretest N S L U V K i h a p q pos neg c = true) :
    let x := (i:ℝ)/N
    let z := 1-x^2
    let e := c/(S:ℝ) - allowance S pos neg
    a / ((S:ℝ)*N^2) ≤ signed S U V z + x - h/(S:ℝ)*x^2 - e ∧
    (p:ℝ)/S ≤ evalAt z (0::K)/S ∧ z^2 ≤ (q:ℝ)/S ∧
    (2*max (h/(S:ℝ)) 0 + 10*((L:ℝ)/S))/(8*(N:ℝ)^2) ≤ c/(S:ℝ) := by
  let n := N*N
  let t := n-i*i
  have hn := Nat.mul_pos hN hN
  have hs := (grid_sq hN hi).2
  have hu := run_lo hn t U
  have hv := run_hi hn t V
  have hk := run_lo hn t (0::K)
  unfold t n at hu hv hk
  rw [hs] at hu hv hk
  simp only [pretest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := ht
  dsimp only
  refine ⟨?_,div_le_div_of_nonneg_right ((Nat.cast_le.mpr h₂).trans hk) (by positivity),?_,?_⟩
  · have hh := Nat.cast_le (α := ℝ) |>.mpr h₁
    simp only [Nat.cast_add,Nat.cast_mul] at hh
    unfold signed allowance
    generalize 1-((i:ℝ)/N)^2 = y at hu hv ⊢
    field_simp
    have hb := mul_le_mul_of_nonneg_right (sub_le_sub hu hv) (sq_nonneg (N:ℝ))
    linarith only [hh,hb]
  · rw [← hs]
    have hh := Nat.cast_le (α := ℝ) |>.mpr h₃
    simp only [Nat.cast_mul] at hh ⊢
    field_simp
    linarith only [hh]
  · rw [max_eq_left (by positivity : 0 ≤ (h:ℝ)/S)]
    have hh := Nat.cast_le (α := ℝ) |>.mpr h₄
    push_cast at hh
    field_simp
    linarith only [hh]

#print axioms pretest_sound
end Response.SATSign.Tagged.Packing