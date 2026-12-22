module

public import BookPrivateCavityRoots
public import CriticalQueryTrueResidualSimplePathsFormalDeficit
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory BigOperators JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.BlockAssembly JSP960.BookSingleSurvival.Observable
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open scoped ENNReal Classical
noncomputable section
variable {g : Graph} {os : List Offer} {L : ℕ}

theorem path_three_private_product_calibrated
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (focus : Fin 3→Finset (CutEdge g))
    (n : ℕ) (t q ε : ℝ) (hq : 0≤q) (hε : 0≤ε) (hε4 : ε≤1/4) :
    let ν := Measure.pi (fun _ : Address (Fin 3) g os L=>μ)
    let tags := List.ofFn (id : Fin 3→Fin 3)
    let pass := fun i=>(ν (rootPass (rootCall i (focus i)) n t)).toReal
    (∀ i,(1-ε)*q≤pass i ∧ pass i≤(1+ε)*q) →
    let P := (ν {x|((book (fun o=>catalog (nextCall o)) n (rootInput tags focus t)).run x).2=true}).toReal
    (1-4*ε)*q^3≤P ∧ P≤(1+4*ε)*q^3 := by
  dsimp only
  intro h
  let tags := List.ofFn (id : Fin 3→Fin 3)
  let ν := Measure.pi (fun _ : Address (Fin 3) g os L=>μ)
  let qᵢ := fun i=>(ν (rootPass (rootCall i (focus i)) n t)).toReal
  let P := (ν {x|((book (fun o=>catalog (nextCall o)) n (rootInput tags focus t)).run x).2=true}).toReal
  have ht : tags.toFinset=(univ : Finset (Fin 3)) := by
    ext i
    fin_cases i <;> simp [tags]
  have hP : P=∏ i : Fin 3,qᵢ i := by
    unfold P
    have h := canonical_private_book_product (g:=g) (os:=os) (L:=L) μ tags focus n t
    dsimp only at h
    rw [ht] at h
    change (ν {x|((book (fun o=>catalog (nextCall o)) n (rootInput tags focus t)).run x).2=true}).toReal=_
    rw [h,ENNReal.toReal_prod]
  have hLower : ((1-ε)*q)^3≤P := by
    rw [hP]
    have hL : (∏ _i : Fin 3,(1-ε)*q)≤∏ i : Fin 3,qᵢ i :=
      prod_le_prod₀ (fun _ _=>mul_nonneg (by linarith) hq) (fun i _=>(h i).1)
    simpa only [prod_const,Fintype.card_fin] using! hL
  have hUpper : P≤((1+ε)*q)^3 := by
    rw [hP]
    have hU : (∏ i : Fin 3,qᵢ i)≤∏ _i : Fin 3,(1+ε)*q :=
      prod_le_prod₀ (fun _ _=>ENNReal.toReal_nonneg) (fun i _=>(h i).2)
    simpa only [prod_const,Fintype.card_fin] using! hU
  have hL : 1-4*ε≤(1-ε)^3 := by
    have h := mul_nonneg (sq_nonneg ε) (show 0≤3-ε by linarith)
    nlinarith only [hε,h]
  have hU : (1+ε)^3≤1+4*ε := by
    have h₁ := mul_le_mul_of_nonneg_right hε4 hε
    have h₂ := mul_le_mul_of_nonneg_right hε4 (sq_nonneg ε)
    nlinarith only [h₁,h₂,hε]
  rw [mul_pow] at hLower hUpper
  exact ⟨(mul_le_mul_of_nonneg_right hL (pow_nonneg hq _)).trans hLower,
    hUpper.trans (mul_le_mul_of_nonneg_right hU (pow_nonneg hq _))⟩

end
end JSP960.TerminalDegreeAdaptive

