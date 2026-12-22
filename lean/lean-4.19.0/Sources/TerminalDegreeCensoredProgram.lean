module

public import TerminalDegreeGridEventTransfer
public import BookSingleSurvivalEager
@[expose] public section

/-!
# Adaptive censored read programs on one reused physical priority array

Physical eligibility/repeats are checked before each query. The checker
is allowed to depend on every earlier answer. Conditional laws on frozen
real fibres and fresh private occurrences use one and the same recursive
kernel; an impossible fibre needs no division.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable JSP960.BookSingleSurvival
noncomputable section
variable {K O V A : Type*} [DecidableEq K]

/-- Return the completed uncensored value, or stop just before the first
forbidden query. The private occurrence and physical type can differ. -/
def degreeCensoredEval {E : Type*}
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool)
    (get : E→V) (seen : Finset K) (h : List (O×V)) :
    Program O V A→Option A
  | .stop a=>some a
  | .ask o f=>if physical o∈seen ∨ reject h o=true then none
    else degreeCensoredEval physical key reject get (insert (physical o) seen)
      ((o,get (key o))::h) (f (get (key o)))

variable [Fintype V]
/-- The answer kernel refers to the address before looking up either
actual or private labels. It never reads a forbidden priority. -/
def degreeCensoredWeight (physical : O→K) (reject : List (O×V)→O→Bool)
    (Q : O→FiniteLaw V) (test : Option A→Prop) [DecidablePred test] (seen : Finset K) (h : List (O×V)) :
    Program O V A→ℝ
  | .stop a=>if test (some a) then 1 else 0
  | .ask o f=>if physical o∈seen ∨ reject h o=true then (if test none then 1 else 0)
    else ∑ b, (Q o).mass b*
       degreeCensoredWeight physical reject Q test (insert (physical o) seen) ((o,b)::h) (f b)

section Fibres
variable {E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def degreeReadFibre (U : Finset E) (x : E→V) (y : E→V) : Prop :=
  ∀ e∈U,y e=x e

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem degree_read_fibre_insert (U : Finset E) (x y : E→V) (e : E) (b : V) (he : e∉U) :
    (degreeReadFibre U x y ∧ y e=b) ↔
      degreeReadFibre (insert e U) (Function.update x e b) y := by
  classical
  constructor
  · rintro ⟨hy,hb⟩ j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa using hb
    · have hn : j≠e:=fun hh=>he (hh ▸ hj)
      simpa [Function.update_of_ne hn] using hy j hj
  · intro hy
    refine ⟨?_,by simpa using hy e (mem_insert_self ..)⟩
    intro j hj
    have hn : j≠e:=fun hh=>he (hh ▸ hj)
    simpa [Function.update_of_ne hn] using hy j (mem_insert_of_mem hj)

theorem degree_read_fibre_new_atom (P : E→FiniteLaw V)
    (U : Finset E) (x : E→V) (e : E) (b : V) (he : e∉U) :
    probability (piLaw P) (fun y=>degreeReadFibre U x y ∧ y e=b) =
      probability (piLaw P) (degreeReadFibre U x)*(P e).mass b := by
  classical
  simp_rw [degree_read_fibre_insert U x _ e b he]
  unfold degreeReadFibre
  rw [finite_priority_cylinder_mass,finite_priority_cylinder_mass,prod_insert he,
    Function.update_self]
  have hh : (∏ j∈U,(P j).mass (Function.update x e b j))=∏ j∈U,(P j).mass (x j) := by
    apply prod_congr rfl
    intro j hj
    have hne : j≠e := fun h => he (h ▸ hj)
    rw [Function.update_of_ne hne]
  rw [hh,mul_comm]

omit [DecidableEq E] [DecidableEq V] in
theorem degree_probability_split_key (P : FiniteLaw E) (key : E→V)
    (K₀ : V→E→Prop) :
    probability P (fun x=>K₀ (key x) x)=
      ∑ b,probability P (fun x=>key x=b ∧ K₀ b x) := by
  classical
  unfold probability
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (key x)]
  · by_cases h : K₀ (key x) x <;> simp [h]
  · intro b _ hb
    rw [ite_eq_right (fun h=>hb h.1.symm)]
  · simp

/-- The complete normalized program law given any previously read
physical fibre. The only index assumption is that every unblocked
future physical type uses an unread *evaluation key*. For actual
evaluation take the key to be the physical type; for the private
evaluation take the key to be the occurrence itself. -/
theorem degree_censored_eval_fibre
    (P : E→FiniteLaw V) (physical : O→K) (key : O→E)
    (reject : List (O×V)→O→Bool) (test : Option A→Prop) [DecidablePred test]
    (program : Program O V A)
    (seen : Finset K) (h : List (O×V)) (U : Finset E) (x : E→V)
    (hOld : ∀ o,key o∈U→physical o∈seen)
    (hCompat : ∀ i j,key i=key j→physical i=physical j) :
    probability (piLaw P) (fun y=>degreeReadFibre U x y ∧
      test (degreeCensoredEval physical key reject y seen h program))=
      probability (piLaw P) (degreeReadFibre U x)*
        degreeCensoredWeight physical reject (P∘key) test seen h program := by
  classical
  induction program generalizing seen h U x with
  | stop a =>
    by_cases ha : test (some a) <;> simp [degreeCensoredEval,degreeCensoredWeight,ha,probability_const]
  | ask o f ih =>
    by_cases hd : physical o∈seen ∨ reject h o=true
    · by_cases ha : test none <;>
        simp [degreeCensoredEval,degreeCensoredWeight,hd,ha,probability_const]
    · have hNot : key o∉U:=fun hh=>hd (Or.inl (hOld o hh))
      simp only [degreeCensoredEval,degreeCensoredWeight,ite_eq_right hd,Function.comp_apply]
      rw [degree_probability_split_key (piLaw P) (fun y=>y (key o))
           (fun b y=>degreeReadFibre U x y ∧
             test (degreeCensoredEval physical key reject y (insert (physical o) seen) ((o,b)::h) (f b))),
          mul_sum]
      apply sum_congr rfl
      intro b _
      have hEq (y : E→V) :
          (y (key o)=b ∧ degreeReadFibre U x y ∧
             test (degreeCensoredEval physical key reject y (insert (physical o) seen) ((o,b)::h) (f b))) ↔
          (degreeReadFibre (insert (key o) U) (Function.update x (key o) b) y ∧
             test (degreeCensoredEval physical key reject y (insert (physical o) seen) ((o,b)::h) (f b))) := by
        rw [←degree_read_fibre_insert U x y (key o) b hNot]
        tauto
      simp_rw [hEq]
      have hNew (j : O) (hj : key j∈insert (key o) U) : physical j∈insert (physical o) seen := by
        rcases mem_insert.mp hj with hJ|hJ
        · exact mem_insert.mpr (Or.inl (hCompat j o hJ))
        · exact mem_insert.mpr (Or.inr (hOld j hJ))
      rw [ih b _ _ _ _ hNew]
      unfold degreeReadFibre
      rw [finite_priority_cylinder_mass,finite_priority_cylinder_mass,prod_insert hNot,Function.update_self]
      have hB : (∏ j∈U,(P j).mass (Function.update x (key o) b j))=∏ j∈U,(P j).mass (x j) := by
        apply prod_congr rfl
        intro j hj
        have hne : j≠key o := fun hJ => hNot (hJ ▸ hj)
        rw [Function.update_of_ne hne]
      rw [hB]
      ring

#print axioms degree_censored_eval_fibre
end Fibres
end
end JSP960.TerminalDegreeAdaptive
