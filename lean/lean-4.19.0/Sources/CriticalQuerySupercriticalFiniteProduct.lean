module

public import CriticalQueryIndependentFields
public import CriticalQuerySeededReferenceConditionalLaw
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem native_product_event_factor (P : I→FiniteLaw X) (B : I→X→Prop) :
    eventProb (piLaw P) (fun x=>∀ i,B i (x i))=∏ i,eventProb (P i) (B i) := by
  unfold eventProb
  let w (i : I) (a : X) := if B i a then (P i).mass a else 0
  have h (x : I→X) :
      (@ite ℝ (∀ i,B i (x i)) (Classical.propDecidable _) ((piLaw P).mass x) 0)=∏ i,w i (x i) := by
    by_cases hx : ∀ i,B i (x i)
    · rw [ite_eq_left hx]
      exact prod_congr rfl (fun i _=>by simp [w,hx i])
    · rw [ite_eq_right hx]
      obtain ⟨i,hi⟩ : ∃ i,¬B i (x i) := not_forall.mp hx
      exact (prod_eq_zero (mem_univ i) (by simp [w,hi])).symm
  calc
    _ = ∑ x : I→X,∏ i,w i (x i) := sum_congr rfl (fun x _=>h x)
    _ = _ := by rw [←Fintype.piFinset_univ,sum_prod_piFinset]

theorem native_product_exact_cylinder (P : I→FiniteLaw X) (S : Finset I) (v : I→X) :
    eventProb (piLaw P) (fun x=>∀ i∈S,x i=v i)=∏ i∈S,(P i).mass (v i) := by
  let B (i : I) (w : X) := i∈S→w=v i
  have h := native_product_event_factor P B
  change eventProb (piLaw P) (fun x=>∀ i∈S,x i=v i)=_ at h
  rw [h]
  have hX : (univ : Finset I).filter (fun i=>i∈S)=S := by ext i; simp
  conv_rhs => rw [←hX,prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases hi : i∈S
  · simp only [hi,ite_true,B,true_implies]
    rw [seeded_eventProb_filter]
    have he : (univ : Finset X).filter (fun w=>w=v i)={v i} := by ext x; simp
    rw [he,sum_singleton]
  · simp only [hi,ite_false,B,false_implies,eventProb_true]

theorem native_product_fresh_exact (P : I→FiniteLaw X) (S : Finset I) (v : I→X)
    (j : I) (hj : j∉S) (w : X) :
    eventProb (piLaw P) (fun x=>(∀ i∈S,x i=v i)∧x j=w)=
      (P j).mass w*eventProb (piLaw P) (fun x=>∀ i∈S,x i=v i) := by
  classical
  let z (i : I) := if i=j then w else v i
  have h : (fun x : I→X=>(∀ i∈S,x i=v i)∧x j=w)=(fun x : I→X=>∀ i∈insert j S,x i=z i) := by
    funext x
    apply propext
    constructor
    · intro hx i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa [z] using hx.2
      · simpa [z,show i≠j from fun e=>hj (e ▸ hi)] using hx.1 i hi
    · intro hx
      constructor
      · intro i hi
        simpa [z,show i≠j from fun e=>hj (e ▸ hi)] using hx i (mem_insert_of_mem hi)
      · simpa [z] using hx j (mem_insert_self _ _)
  rw [h,native_product_exact_cylinder,native_product_exact_cylinder,prod_insert hj]
  have hh : ∏ i∈S,(P i).mass (z i)=∏ i∈S,(P i).mass (v i) := by
    apply prod_congr rfl
    intro i hi
    simp [z,show i≠j from fun h=>hj (h ▸ hi)]
  rw [hh,show z j=w by simp [z]]

#print axioms native_product_fresh_exact
end
end JSP960.CriticalQuery.FixedSample

