module

public import SATTaggedSix
public import SATTaggedHorner
@[expose] public section

/-! Soundness up to the two one-dimensional low/high column prices.
Scale S is the common denominator of the frozen directions, Q of the rate.
No rounding is hidden in the packed linear form. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing

def rates (N S Q D i h a p q : Nat) : Row :=
  ⟨Q*i*S*a, Q*S*S*(N*N), Q*i*S*h,
    D*i*(N*N)*S, D*i*(N*N)*p, D*i*(N*N)*q⟩

theorem priced_row {N S Q D i h a p q k u v w : Nat}
    (hN : 0 < N) (hS : 0 < S) (hQ : 0 < Q) (hi : 0 < i)
    (hC : (rates N S Q D i h a p q).neg w k ≤
      (rates N S Q D i h a p q).pos u v k) :
    (k:ℝ)/i ≤ a / ((S:ℝ)*N^2) + (h:ℝ)/S*((k:ℝ)/N)^2 +
      (D:ℝ)/Q*((u:ℝ)/S + (v:ℝ)/S*((p:ℝ)/S) - (w:ℝ)/S*((q:ℝ)/S)) := by
  have he : ((rates N S Q D i h a p q).neg w k : ℝ) ≤
      ((rates N S Q D i h a p q).pos u v k : ℝ) := by exact_mod_cast hC
  simp only [Row.neg,Row.pos,rates,Nat.cast_add,Nat.cast_mul] at he
  field_simp
  linarith only [he]

def assembled (A B C : List Nat) (N b : Nat) : Row :=
  arrays (N+1) b (col false N A) (col false N B) (col true N C)

theorem test_point {N S Q D i h a p q b L : Nat}
    {A B C : List Nat} {T : Row}
    (hN : 0 < N) (hS : 0 < S) (hQ : 0 < Q) (hi : 0 < i)
    (hA : A.sum ≤ L) (hB : B.sum ≤ L) (hC : C.sum ≤ L)
    (hT : T = assembled A B C N b)
    (ht : tests b L N T (rates N S Q D i h a p q) = true) (k : Nat) (hk : k ≤ N) :
    let y := (k:ℝ)/N
    let F (W : List Nat) := y^2 * evalAt (1-y^2) (0::W)
    (k:ℝ)/i ≤ a / ((S:ℝ)*N^2) + (h:ℝ)/S*y^2 +
      (D:ℝ)/Q*(F A/S + F B/S*((p:ℝ)/S) - F C/S*((q:ℝ)/S)) := by
  have hh := tests_sound hT
    (fun _ hj => (col_le hN hj false A).trans hA)
    (fun _ hj => (col_le hN hj false B).trans hB)
    (fun _ hj => (col_le hN hj true C).trans hC) ht k hk
  refine (priced_row hN hS hQ hi hh).trans ?_
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub
    (add_le_add (div_le_div_of_nonneg_right (col_lo hN hk A) (by positivity))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (col_lo hN hk B) (by positivity)) (by positivity)))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (col_hi hN hk C) (by positivity)) (by positivity))

#print axioms test_point
end Response.SATSign.Tagged.Packing
