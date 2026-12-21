module

public import SATTaggedTerms
public import SATTaggedNodePrice
@[expose] public section

/-! Connect a signed slope price to a genuine vertical witness on the
martingale grid, including both rounding directions. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

theorem price_column {N S Q D i h a p q b L r : Nat}
    {A B C : List Nat} {T : Row}
    (hN : 0 < N) (hS : 0 < S) (hQ : 0 < Q) (hi : 0 < i)
    (hA : A.sum ≤ L) (hB : B.sum ≤ L) (hC : C.sum ≤ L)
    (ha : A.length = r) (hb : B.length = r) (hc : C.length = r)
    (hT : T = assembled A B C N b)
    (ht : tests b L N T (rates N S Q D i h a p q) = true)
    {P K : ℝ → ℝ} {e : ℝ}
    (hP : a / ((S:ℝ)*N^2) ≤ P (1-((i:ℝ)/N)^2) + (i:ℝ)/N - h/(S:ℝ)*((i:ℝ)/N)^2 - e)
    (hp : (p:ℝ)/S ≤ K (1-((i:ℝ)/N)^2))
    (hq : (1-((i:ℝ)/N)^2)^2 ≤ (q:ℝ)/S)
    (k : Nat) (hk : k ≤ N) :
    let d := (D:ℝ)/Q
    e ≤ node (envelope P K (column A d S) (column B d S) (column C d S) r)
      ((i:ℝ)/N) ((k:ℝ)/N) ((h:ℝ)/S) := by
  let x := (i:ℝ)/N
  let y := (k:ℝ)/N
  let d := (D:ℝ)/Q
  have hx : y/x = (k:ℝ)/i := by unfold x y;field_simp
  have h₂ : y ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold y;positivity, (div_le_one (by positivity : 0 < (N:ℝ))).2 (by exact_mod_cast hk)⟩
  have h₃ : term y B/S*((p:ℝ)/S) ≤ term y B/S*K (1-x^2) :=
    mul_le_mul_of_nonneg_left hp (div_nonneg (term_nn B y h₂) (by positivity))
  have h₄ : term y C/S*(1-x^2)^2 ≤ term y C/S*((q:ℝ)/S) :=
    mul_le_mul_of_nonneg_left hq (div_nonneg (term_nn C y h₂) (by positivity))
  have hh := mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add (le_refl (term y A/S)) h₃) h₄) (by unfold d; positivity : 0 ≤ d)
  have ht' := test_point hN hS hQ hi hA hB hC hT ht k hk
  change (k:ℝ)/i ≤ a / ((S:ℝ)*N^2) + (h:ℝ)/S*y^2 +
    d*(term y A/S + term y B/S*((p:ℝ)/S) - term y C/S*((q:ℝ)/S)) at ht'
  change e ≤ node (envelope P K (column A d S) (column B d S) (column C d S) r) x y _
  rw [node, node_eq A B C r P K ha hb hc,hx]
  unfold x y at *
  linarith only [hP,ht',hh]

#print axioms price_column
end Response.SATSign.Tagged.Packing
