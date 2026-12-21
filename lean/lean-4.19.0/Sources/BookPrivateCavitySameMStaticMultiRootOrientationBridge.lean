module

public import BookPrivateCavitySameMStaticMultiRootVariance
public import BookPrivateCavitySameMColorRowsParity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem rowOK_iff_no_two (A : V→V→Bool) (l r : V→Bool) :
    rowOK A l r ↔ ∀ b : Bool,∀ x y,
      (if b then r else l) x = true → (if b then r else l) y = true → A x y = true → False := by
  constructor
  · intro h b x y hx hy hxy
    obtain ⟨hl,hr⟩ := h x y hxy
    cases b <;> simp_all
  · intro h x y hxy
    constructor
    · cases hx : l x <;> cases hy : l y <;> simp [hx,hy]
      exact (h false x y hx hy hxy).elim
    · cases hx : r x <;> cases hy : r y <;> simp [hx,hy]
      exact (h true x y hx hy hxy).elim

theorem row_mod_eq_iff_sign (k j : ℕ) :
    k%2=j%2 ↔ (-1:ℝ)^k=(-1:ℝ)^j := by
  rw [neg_one_pow_mod_two,neg_one_pow_mod_two]
  have h1 : k%2<2 := Nat.mod_lt _ (by decide)
  have h2 : j%2<2 := Nat.mod_lt _ (by decide)
  by_cases hk : k%2=1 <;> by_cases hj : j%2=1 <;> norm_num [hk,hj] <;> omega

theorem colourPairAllowed_to_orientation_fibre (A : V→V→Bool) (r₀ r : Bool→V→Bool) (p : ℕ)
    (h₀ : colourPairAllowed A r₀ r₀ p) :
    colourPairAllowed A r₀ r p ↔
      ((∀ x,rowShape (r false) (r true) x=rowShape (r₀ false) (r₀ true) x) ∧
      rowOK A (r false) (r true)) ∧ rowParityRelative (r₀ false) (r₀ true) (r false) (r true) 0 0 true := by
  have hB : (∀ b : Bool,∀ x y, r b x=true → r b y=true → A x y=true → False) ↔
      rowOK A (r false) (r true) := by
    rw [rowOK_iff_no_two]
    constructor <;> intro h b <;> cases b
    · simpa using h false
    · simpa using h true
    · simpa using h false
    · simpa using h true
  unfold colourPairAllowed at h₀ ⊢
  rw [hB]
  unfold rowShape rowParityRelative
  simp only [zero_add,boolSign,if_true,mul_one,←row_mod_eq_iff_sign,boolNat]
  constructor
  · rintro ⟨hs,hp,hR⟩
    exact ⟨⟨hs,hR⟩,(hp false).trans (h₀.2.1 false).symm,(hp true).trans (h₀.2.1 true).symm⟩
  · rintro ⟨⟨hs,hR⟩,hf,ht⟩
    refine ⟨hs,?_ ,hR⟩
    intro b
    cases b
    · exact hf.trans (h₀.2.1 false)
    · exact ht.trans (h₀.2.1 true)

end JSP960.BookPrivateCavity.SameM
