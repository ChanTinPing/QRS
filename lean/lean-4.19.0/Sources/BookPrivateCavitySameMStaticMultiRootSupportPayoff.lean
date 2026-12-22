module

public import BookPrivateCavitySameMStaticMultiRootSupportVariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V J : Type*} [Fintype V] [Fintype J] [DecidableEq J] [DecidableEq V]

def xorRowsSupport (r : Bool→V→Bool) : Finset V :=
  Finset.univ.filter (fun x=>r false x≠r true x)

omit [Fintype V] [DecidableEq V] in
theorem rowSign_abs (r : Bool→V→Bool) (x : V) :
    |rowSign r x|=if r false x=r true x then 0 else 1 := by
  cases h1 : r false x <;> cases h2 : r true x <;> norm_num [rowSign,h1,h2]

theorem actual_rowCross_support_bound (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (h₀ : colourPairAllowed A r₀ r₀ p) (comp : V→J) (rep : J→V)
    (hrep : ∀ i,comp (rep i)=i ∧ r₀ false (rep i)≠r₀ true (rep i))
    (hpath : ∀ x,r₀ false x≠r₀ true x → Relation.ReflTransGen
      (exclusiveEdge A (r₀ false) (r₀ true)) x (rep (comp x)))
    (hcomp : ∀ x y,A x y=true → r₀ false x≠r₀ true x → r₀ false y≠r₀ true y → comp x=comp y)
    (W : V×V→ℝ)
    (hO : 5≤(oddComponents (exclusiveRootCount comp (r₀ false) (r₀ true))
      (exclusiveRootCount comp (r₀ true) (r₀ false))).card)
    (B : ℝ) (hB : 0≤B)
    (hW : ∀ xy,xy.1∈xorRowsSupport r₀ → xy.2∈xorRowsSupport r₀ → |W xy|≤B) :
    pairColourE A r₀ p (rowCrossPayoff comp W)=0 ∧
      pairColourE A r₀ p (fun q=>(rowCrossPayoff comp W q)^2) ≤
        4*B^2*(restrictedComponentSquareMass (xorRowsSupport r₀) comp)^2 := by
  obtain ⟨hMean,hVar⟩ := actual_rowCross_payoff_null A r₀ p h₀ comp rep hrep hpath hcomp W hO
  refine ⟨hMean,?_⟩
  rw [hVar]
  apply crossCoeff_sq_sum_restricted_le (xorRowsSupport r₀) comp _ B hB
  · intro xy
    rw [abs_mul,abs_mul,rowSign_abs,rowSign_abs]
    by_cases hx : r₀ false xy.1=r₀ true xy.1 <;> by_cases hy : r₀ false xy.2=r₀ true xy.2
    · simp [hx,hy,hB]
    · simp [hx,hy,hB]
    · simp [hx,hy,hB]
    · simp only [hx,hy,ite_false,mul_one]
      exact hW xy (by simp [xorRowsSupport,hx]) (by simp [xorRowsSupport,hy])
  · intro xy h
    have he : ¬(r₀ false xy.1≠r₀ true xy.1 ∧ r₀ false xy.2≠r₀ true xy.2) := by
      simpa [xorRowsSupport] using h
    push Not at he
    by_cases h₁ : r₀ false xy.1=r₀ true xy.1
    · simp [rowSign,h₁]
    · simp [rowSign,he h₁]

end JSP960.BookPrivateCavity.SameM
