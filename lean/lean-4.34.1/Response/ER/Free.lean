module

public import Response.ER.Slots
public import Response.ER.Split
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER
variable {V : Type} [DecidableEq V] {k : ℕ}

open scoped Classical in
def admitted (s : Finset V) (a : V → State k) (t : Solutions V k) : ℝ :=
  if ∃ σ ∈ t, ∀ i ∈ s, σ i ∈ a i then 1 else 0

def freeAt (E : Ensemble V k) (s : Finset V) (x : ℝ) :=
  ∀ a : V → State k, E.run (admitted s a) = x * ∏ i ∈ s, live (a i)

def carrying (E : Ensemble V k) (s : Finset V) (i : V) (x : ℝ) (F : State k → ℝ) :=
  ∀ a : V → State k, E.run (admitted (insert i s) a) =
    x * (∏ j ∈ s, live (a j)) * F (a i)

theorem begin_mark {s : Finset V} {i : V} (hi : i ∉ s) {E : Ensemble V k} {x : ℝ}
    (h : freeAt E (insert i s) x) : carrying E s i x live := by
  intro a
  rw [h,prod_insert hi]
  ring

theorem end_mark {s : Finset V} {i : V} (hi : i ∉ s) {E : Ensemble V k} {x : ℝ}
    {F : State k → ℝ} (h : carrying E s i x F) : freeAt E s (x * F univ) := by
  classical
  intro a
  let b := Function.update a i univ
  have he : admitted (insert i s) b = admitted s a := by
    funext t
    have hs (j : V) (hj : j ∈ s) : b j = a j := Function.update_of_ne
      (show j ≠ i by rintro rfl; exact hi hj) _ _
    simp only [admitted,forall_mem_insert,show b i = univ from Function.update_self ..,
      mem_univ,true_and]
    congr 1
    apply propext
    exact ⟨fun ⟨σ,hσ,h'⟩ => ⟨σ,hσ,fun j hj => hs j hj ▸ h' j hj⟩,
      fun ⟨σ,hσ,h'⟩ => ⟨σ,hσ,fun j hj => (hs j hj).symm ▸ h' j hj⟩⟩
  have hp : ∏ j ∈ s, live (b j) = ∏ j ∈ s, live (a j) :=
    prod_congr rfl (fun j hj => congrArg live (Function.update_of_ne
      (show j ≠ i by rintro rfl;exact hi hj) _ _))
  rw [← he,h,hp,show b i = univ from Function.update_self ..]
  ring

theorem admitted_forbid (s : Finset V) (i : V) (a : V → State k) (c : Fin k) (t : Solutions V k) :
    admitted (insert i s) a (forbid t i c) =
      admitted (insert i s) (Function.update a i ((a i).erase c)) t := by
  classical
  have he (σ : V → Fin k) :
      (σ ∈ forbid t i c ∧ ∀ j ∈ insert i s, σ j ∈ a j) ↔
      (σ ∈ t ∧ ∀ j ∈ insert i s, σ j ∈ Function.update a i ((a i).erase c) j) := by
    rw [forbid,mem_filter]
    constructor
    · rintro ⟨⟨ht,hc⟩,h⟩
      refine ⟨ht,fun j hj => ?_⟩
      by_cases hij : j = i
      · subst j; simpa [hc] using h i hj
      rw [Function.update_of_ne hij]
      exact h j hj
    · rintro ⟨ht,h⟩
      have hi := h i (mem_insert_self i s)
      rw [Function.update_self,mem_erase] at hi
      refine ⟨⟨ht,hi.1⟩,fun j hj => ?_⟩
      by_cases hij : j = i
      · exact hij.symm ▸ hi.2
      simpa [Function.update_of_ne hij] using h j hj
  unfold admitted
  simp_rw [he]

theorem step_mark (hk : 2 ≤ k) {s : Finset V} {i : V} (hi : i ∉ s) {E : Ensemble V k} {x : ℝ}
    {F : State k → ℝ} (h : carrying E s i x F) (y : UnitInterval) :
    carrying (advance (unary hk i y) E) s i x (step y.val F) := by
  classical
  intro a
  have h₀ (t : Solutions V k) : restrictBy (unary hk i y) none t = t := by
    ext σ; rw [restrictBy,mem_filter]; simp [unary]
  have h₁ (t : Solutions V k) (c : Fin k) :
      restrictBy (unary hk i y) (some c) t = forbid t i c := by
    ext σ; rw [restrictBy,mem_filter]; simp [unary,forbid]
  have ht (c : Fin k) :
      E.run (admitted (insert i s) (Function.update a i ((a i).erase c))) =
        x * (∏ j ∈ s, live (a j)) * F ((a i).erase c) := by
    rw [h,Function.update_self]
    congr 2
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
  let R := fun c => admitted (insert i s) (Function.update a i ((a i).erase c))
  have hlin :
      E.run (fun t => y.val * admitted (insert i s) a t + (1-y.val)/k * ∑ c, R c t) =
      y.val * E.run (admitted (insert i s) a) + (1-y.val)/k * ∑ c, E.run (R c) := by
    obtain ⟨Γ,hg,w,b,_,_,he⟩ := E.rep
    let _ := hg
    simp only [he,average,mul_add,sum_add_distrib,mul_sum]
    congr 1
    · apply sum_congr rfl; intro _ _; ring
    · rw [sum_comm]; simp only [mul_left_comm]
  simp only [advance,Fintype.sum_option,h₀,h₁,admitted_forbid]
  simp only [unary,← mul_sum]
  rw [hlin,h]
  simp only [R,ht,step,← mul_sum]
  ring
end Response.ER
