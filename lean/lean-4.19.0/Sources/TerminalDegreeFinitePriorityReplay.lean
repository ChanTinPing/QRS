module

public import CriticalQueryIndependentFields
public import CriticalQueryPredictableRareStop
@[expose] public section

/-!
# Adaptive finite-priority cylinders

The read order is chosen from actual answers, and the tape can be cut at
any transcript-measurable stopping time. There is no presumption that
the indices queried by a previous degree experiment were deterministic.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable
noncomputable section
variable {E A : Type*} [Fintype E] [DecidableEq E] [Fintype A]

def gridAddresses (ask : List A→E) (h : List A) : List A→List (E×A)
  | []=>[]
  | b::bs=>(ask h,b)::gridAddresses ask (b::h) bs

def gridRead (ask : List A→E) (x : E→A) (h : List A) : ℕ→List A
  | 0=>[]
  | n+1=>let b:=x (ask h); b::gridRead ask x (b::h) n

omit [Fintype E] [Fintype A] [DecidableEq E] in
theorem grid_read_exact_cylinder (ask : List A→E) (x : E→A) (h a : List A) :
    gridRead ask x h a.length=a↔∀ p∈gridAddresses ask h a,x p.1=p.2 := by
  induction a generalizing h with
  | nil => simp [gridRead,gridAddresses]
  | cons b bs ih =>
    simp only [List.length_cons,gridRead,List.cons.injEq,gridAddresses,List.mem_cons,Prod.forall]
    constructor
    · rintro ⟨hb,hr⟩ e c (he|he)
      · simpa only [(Prod.mk.inj he).1,(Prod.mk.inj he).2] using hb
      · rw [hb] at hr
        exact (ih (b::h)).mp hr (e,c) he
    · intro hAll
      have hb := hAll (ask h) b (Or.inl rfl)
      refine ⟨hb,?_⟩
      rw [hb]
      exact (ih (b::h)).mpr fun p hp=>hAll p.1 p.2 (Or.inr hp)

theorem finite_priority_cylinder_mass [DecidableEq A]
    (P : E→FiniteLaw A) (S : Finset E) (x : E→A) :
    probability (piLaw P) (fun y=>∀ e∈S,y e=x e)=∏ e∈S,(P e).mass (x e) := by
  classical
  let row : E→A→ℝ:=fun e y=>if e∈S ∧ y≠x e then 0 else (P e).mass y
  have hh (y : E→A) :
      (if ∀ e∈S,y e=x e then (piLaw P).mass y else 0)=∏ e,row e (y e) := by
    by_cases h : ∀ e∈S,y e=x e
    · rw [ite_eq_left h]
      exact prod_congr rfl (fun e _=>by
        have hn : ¬(e∈S ∧ y e≠x e) := fun u=>u.2 (h e u.1)
        simp [row,hn])
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨e,he,hd⟩:=h
      exact (prod_eq_zero (mem_univ e) (by simp [row,he,hd])).symm
  unfold probability
  trans ∑ y : E→A,∏ e,row e (y e)
  · apply sum_congr rfl
    intro y _
    by_cases h : ∀ e∈S,y e=x e
    · rw [ite_eq_left h]
      have hy := hh y
      rwa [ite_eq_left h] at hy
    · rw [ite_eq_right h]
      have hy := hh y
      rwa [ite_eq_right h] at hy
  rw [←Fintype.piFinset_univ,sum_prod_piFinset]
  have hS : univ.filter (fun e=>e∈S)=S := by ext e; simp
  nth_rw 1 [←hS]
  rw [prod_filter]
  apply prod_congr rfl
  intro e _
  by_cases he : e∈S
  · simp [row,he,ne_eq,ite_not,sum_ite_eq',mem_univ]
  · simp [row,he,(P e).total]

/-- Given a realised adaptive history, the next unread label has
exactly its unconditional law, in unnormalized form (including
zero-probability histories). -/
theorem finite_grid_history_fresh_atom [DecidableEq A]
    (P : E→FiniteLaw A) (ask : List A→E) (h a : List A)
    (x : E→A) (hx : gridRead ask x h a.length=a)
    (e : E) (he : e∉(gridAddresses ask h a).map Prod.fst) (b : A) :
    probability (piLaw P) (fun y=>gridRead ask y h a.length=a ∧ y e=b)=
      probability (piLaw P) (fun y=>gridRead ask y h a.length=a)*(P e).mass b := by
  classical
  let S := ((gridAddresses ask h a).map Prod.fst).toFinset
  let x' := Function.update x e b
  have hNot : e∉S := by simpa only [S,List.mem_toFinset] using he
  have hA (y : E→A) : gridRead ask y h a.length=a ↔ ∀ j∈S,y j=x j := by
    rw [grid_read_exact_cylinder]
    constructor
    · intro k j hj
      obtain ⟨p,hP,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hj)
      rw [←he,k p hP,(grid_read_exact_cylinder ask x h a).mp hx p hP]
    · intro k p hp
      have hJ : p.1∈S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
      exact (k _ hJ).trans ((grid_read_exact_cylinder ask x h a).mp hx p hp)
  have hB (y : E→A) : gridRead ask y h a.length=a ∧ y e=b ↔ ∀ j∈insert e S,y j=x' j := by
    rw [hA]
    constructor
    · rintro ⟨h,hE⟩ j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [x'] using hE
      · have hn : j≠e:=fun he=>hNot (he ▸ hj)
        simpa [x',Function.update_of_ne hn] using h j hj
    · intro h
      refine ⟨?_,by simpa [x'] using h e (mem_insert_self ..)⟩
      intro j hj
      have hn : j≠e:=fun he=>hNot (he ▸ hj)
      simpa [x',Function.update_of_ne hn] using h j (mem_insert_of_mem hj)
  simp_rw [hB,hA]
  rw [finite_priority_cylinder_mass,finite_priority_cylinder_mass,prod_insert hNot]
  have hp : (∏ j∈S,(P j).mass (x' j))=∏ j∈S,(P j).mass (x j) := by
    apply prod_congr rfl
    intro j hj
    have h : j≠e:=fun he=>hNot (he ▸ hj)
    simp [x',Function.update_of_ne h]
  rw [hp,show x' e=b from Function.update_self e b x,mul_comm]

/-- Restricting to a transcript-measurable statistic or stopping-cut
decision does not affect freshness within a realised tape fibre. -/
theorem finite_grid_history_fresh_conditional_cut [DecidableEq A]
    (P : E→FiniteLaw A) (ask : List A→E) (h a : List A)
    (x : E→A) (hx : gridRead ask x h a.length=a)
    (B : List A→Prop) (hB : B a)
    (e : E) (he : e∉(gridAddresses ask h a).map Prod.fst) (b : A) :
    probability (piLaw P) (fun y=>gridRead ask y h a.length=a ∧ B (gridRead ask y h a.length) ∧ y e=b)=
      probability (piLaw P) (fun y=>gridRead ask y h a.length=a ∧ B (gridRead ask y h a.length))*(P e).mass b := by
  have hh (y : E→A) (hy : gridRead ask y h a.length=a) : B (gridRead ask y h a.length) := hy.symm ▸ hB
  have hi : (fun y=>gridRead ask y h a.length=a∧B (gridRead ask y h a.length)∧y e=b)=
      (fun y=>gridRead ask y h a.length=a∧y e=b) := by
    funext y; exact propext ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hh y h.1,h.2⟩⟩
  have hj : (fun y=>gridRead ask y h a.length=a∧B (gridRead ask y h a.length))=
      (fun y=>gridRead ask y h a.length=a) := by
    funext y; exact propext ⟨And.left,fun h=>⟨h,hh y h⟩⟩
  rw [hi,hj]
  exact finite_grid_history_fresh_atom P ask h a x hx e he b

#print axioms finite_grid_history_fresh_conditional_cut
end
end JSP960.TerminalDegreeAdaptive
