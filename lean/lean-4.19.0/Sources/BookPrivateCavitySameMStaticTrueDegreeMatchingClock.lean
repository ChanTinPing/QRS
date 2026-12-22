module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingGrid
public import CriticalQueryIndependentFields
public import CriticalQueryPredictableRareStop
@[expose] public section
/-! The pivot is genuinely unread on the event that both of its tips
still survive: an already-rung pair with those endpoints would have
matched them. Finite clock fibres then give the correct conditional
hazard by elementary product cancellation, without independence of
activity events. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery JSP960.CriticalQuery.Predictable
open scoped BigOperators Classical
noncomputable section

theorem linkMatchStep_subset {V : Type*} [DecidableEq V] (S : Finset V) (e : V×V) :
    linkMatchStep S e⊆S := by
  unfold linkMatchStep
  split
  · exact (erase_subset _ _).trans (erase_subset _ _)
  · exact Subset.rfl

theorem linkMatch_subset {V : Type*} [DecidableEq V] (S : Finset V) (r : List (V×V)) :
    linkMatch S r⊆S := by
  induction r generalizing S with
  | nil => exact Subset.rfl
  | cons e r ih => exact (ih _).trans (linkMatchStep_subset S e)

theorem surviving_link_pair_not_rung {V : Type*} [DecidableEq V]
    (S : Finset V) (r : List (V×V)) (e : V×V)
    (h1 : e.1∈linkMatch S r) (h2 : e.2∈linkMatch S r) : e∉r := by
  induction r generalizing S with
  | nil => simp
  | cons t r ih =>
    intro he
    rcases List.mem_cons.mp he with h|h
    · subst t
      have h1' := linkMatch_subset (linkMatchStep S e) r h1
      have h2' := linkMatch_subset (linkMatchStep S e) r h2
      have hPair := And.intro (linkMatchStep_subset S e h1') (linkMatchStep_subset S e h2')
      unfold linkMatchStep at h1'
      rw [ite_eq_left hPair] at h1'
      exact (mem_erase.mp (mem_of_mem_erase h1')).1 rfl
    · exact ih (linkMatchStep S t) h1 h2 h

theorem active_pair_clock_unread {I V : Type*} [DecidableEq V]
    (e : I→V×V) (_h : Function.Injective e) (S : Finset V) (rung : List I) (i : I)
    (h1 : (e i).1∈linkMatch S (rung.map e)) (h2 : (e i).2∈linkMatch S (rung.map e)) :
    i∉rung := by
  intro hi
  exact surviving_link_pair_not_rung S (rung.map e) (e i) h1 h2 (List.mem_map_of_mem hi)

theorem finite_clock_rectangle_mass {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (P : I→FiniteLaw X) (S : I→X→Prop) :
    probability (piLaw P) (fun x=>∀ i,S i (x i))=∏ i, probability (P i) (S i) := by
  classical
  let r (i : I) (x : X) := if S i x then (P i).mass x else 0
  have hE (x : I→X) :
      (if ∀ i,S i (x i) then (piLaw P).mass x else 0)=∏ i,r i (x i) := by
    by_cases h : ∀ i,S i (x i)
    · rw [ite_eq_left h]
      exact prod_congr rfl (fun _ _=>by simp [r,h])
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [r,hi])).symm
  unfold probability
  trans ∑ x : I→X,∏ i,r i (x i)
  · apply sum_congr rfl
    intro x _
    by_cases h : ∀ i,S i (x i)
    · rw [ite_eq_left h]
      have hx := hE x
      rwa [ite_eq_left h] at hx
    · rw [ite_eq_right h]
      have hx := hE x
      rwa [ite_eq_right h] at hx
  · rw [←Fintype.piFinset_univ,sum_prod_piFinset]

theorem finite_clock_history_refines_one_coordinate
    {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (P : I→FiniteLaw X) (S : I→X→Prop) (i : I) (C : X→Prop) :
    probability (piLaw P) (fun x=>(∀ j,S j (x j)) ∧ C (x i))*probability (P i) (S i)=
      probability (piLaw P) (fun x=>∀ j,S j (x j))*probability (P i) (fun x=>S i x ∧ C x) := by
  classical
  let T (j : I) (x : X) := S j x ∧ (j=i→C x)
  have he : (fun x : I→X=>(∀ j,S j (x j)) ∧ C (x i))=(fun x=>∀ j,T j (x j)) := by
    funext x
    exact propext ⟨fun ⟨h,hi⟩ j=>⟨h j,fun hj=>hj.symm ▸ hi⟩,fun h=>⟨fun j=>(h j).1,(h i).2 rfl⟩⟩
  rw [he,finite_clock_rectangle_mass,finite_clock_rectangle_mass]
  have hi : i∈(univ : Finset I) := mem_univ i
  rw [←prod_erase_mul _ _ hi,←prod_erase_mul _ (fun j=>probability (P j) (S j)) hi]
  have hr : (∏ j∈(univ : Finset I).erase i,probability (P j) (T j))=
      ∏ j∈(univ : Finset I).erase i,probability (P j) (S j) := by
    apply prod_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp [T,hji]
  rw [hr]
  simp only [T,true_implies]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
