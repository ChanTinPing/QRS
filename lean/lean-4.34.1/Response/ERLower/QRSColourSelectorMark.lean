module

public import Response.ERLower.QRSColourSelectorDerivative
@[expose] public section

open scoped Classical BigOperators
open Finset Real
noncomputable section
namespace Response.ERLower.QRSColour

def oneSelector {n : ℕ} (s : Fin (n+1)) : Fin (n+1) → Bool :=
  @Fin.insertNth n (fun _ => Bool) s true (fun _ => false)

theorem selector_origin_prod {n : ℕ} (x : Fin n → Bool) :
    (∏ i,selectorOrigin (x i))=if x=(fun _ => false) then 1 else 0 := by
  by_cases hx : x=(fun _ => false)
  · subst x
    simp [selectorOrigin]
  · rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact prod_eq_zero (mem_univ i) (by cases h : x i <;> simp [h,selectorOrigin] at hi ⊢)

private theorem selector_product_erase {n : ℕ} (s : Fin (n+1)) (b : Bool) (y : Fin n → Bool) :
    (∏ j∈(univ : Finset (Fin (n+1))).erase s,
        selectorOrigin ((@Fin.insertNth n (fun _ => Bool) s b y) j)) =
      ∏ j,selectorOrigin (y j) := by
  let f (j : Fin (n+1)) :=
    if j=s then 1 else selectorOrigin ((@Fin.insertNth n (fun _ => Bool) s b y) j)
  calc
    _ = ∏ j∈(univ : Finset (Fin (n+1))).erase s,f j := by
      apply prod_congr rfl
      intro j hj
      simp [f,(mem_erase.mp hj).1]
    _ = ∏ j,f j := prod_erase univ (by simp [f])
    _ = _ := by
      rw [Fin.prod_univ_succAbove _ s]
      simp [f,Fin.succAbove_ne,Fin.insertNth_apply_succAbove]

theorem selector_derivative_one_mark {n : ℕ} (F : (Fin (n+1) → Bool) → ℝ) :
    markedResponse F selectorOrigin selectorVelocity =
      ∑ s : Fin (n+1),(F (oneSelector s)-F (fun _ => false)) := by
  unfold markedResponse
  simp only [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) s
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  change
    (∑ b : Bool,∑ y : Fin n → Bool,
      (∏ j∈(univ : Finset (Fin (n+1))).erase s,
        selectorOrigin ((@Fin.insertNth n (fun _ => Bool) s b y) j))*
        selectorVelocity ((@Fin.insertNth n (fun _ => Bool) s b y) s)*
        F (@Fin.insertNth n (fun _ => Bool) s b y)) = _
  simp_rw [selector_product_erase,Fin.insertNth_apply_same,selector_origin_prod,
    ite_mul,zero_mul,one_mul,Finset.sum_ite_eq']
  rw [Fintype.sum_bool]
  have hx : (@Fin.insertNth n (fun _ => Bool) s false (fun _ => false)) = (fun _ => false) := by
    ext i
    refine Fin.succAboveCases s ?_ ?_ i
    · simp
    · intro j; simp
  simp [selectorVelocity,hx,oneSelector,sub_eq_add_neg]

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.selector_derivative_one_mark