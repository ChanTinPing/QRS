module

public import BookPrivateCavitySameMStaticPositiveRootTemplateDegreeInput
@[expose] public section
/-! One-tip response bound for the real link matching proxy. The same
priority roster is replayed in both worlds. The discrepancy moves to
the other endpoint and flips sign when only one world accepts. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
variable {V : Type*} [DecidableEq V]

def linkMatchStep (S : Finset V) (e : V×V) : Finset V :=
  if e.1∈S ∧ e.2∈S then (S.erase e.1).erase e.2 else S

def linkMatch (S : Finset V) : List (V×V)→Finset V
  | []=>S
  | e::r=>linkMatch (linkMatchStep S e) r

def oneTipApart (S T : Finset V) : Prop :=
  (∃ v∈S,S.erase v=T) ∨ ∃ v∈T,T.erase v=S

theorem linkMatchStep_one_erase (S : Finset V) (v : V) (hv : v∈S)
    (e : V×V) (he : e.1≠e.2) :
    oneTipApart (linkMatchStep S e) (linkMatchStep (S.erase v) e) := by
  rcases e with ⟨x,y⟩
  dsimp only at he
  by_cases hS : x∈S ∧ y∈S
  · by_cases hx : x=v
    · subst x
      have hN : ¬(v∈S.erase v ∧ y∈S.erase v) := by simp
      right
      simp only [linkMatchStep,ite_eq_left hS,ite_eq_right hN]
      exact ⟨y,mem_erase.mpr ⟨Ne.symm he,hS.2⟩,rfl⟩
    · by_cases hy : y=v
      · subst y
        have hN : ¬(x∈S.erase v ∧ v∈S.erase v) := by simp
        right
        simp only [linkMatchStep,ite_eq_left hS,ite_eq_right hN]
        exact ⟨x,mem_erase.mpr ⟨hx,hS.1⟩,by ext z; simp only [mem_erase]; tauto⟩
      · have hN : x∈S.erase v ∧ y∈S.erase v :=
          ⟨mem_erase.mpr ⟨hx,hS.1⟩,mem_erase.mpr ⟨hy,hS.2⟩⟩
        left
        simp only [linkMatchStep,ite_eq_left hS,ite_eq_left hN]
        refine ⟨v,by exact mem_erase.mpr ⟨Ne.symm hy,mem_erase.mpr ⟨Ne.symm hx,hv⟩⟩,?_⟩
        ext z
        simp only [mem_erase]
        tauto
  · have hN : ¬(x∈S.erase v ∧ y∈S.erase v) :=
      fun h=>hS ⟨mem_of_mem_erase h.1,mem_of_mem_erase h.2⟩
    left
    simp only [linkMatchStep,ite_eq_right hS,ite_eq_right hN]
    exact ⟨v,hv,rfl⟩

theorem linkMatchStep_one_tip {S T : Finset V} (h : oneTipApart S T)
    (e : V×V) (he : e.1≠e.2) :
    oneTipApart (linkMatchStep S e) (linkMatchStep T e) := by
  rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · exact linkMatchStep_one_erase S v hv e he
  · exact (linkMatchStep_one_erase T v hv e he).symm

theorem linkMatch_one_tip {S T : Finset V} (h : oneTipApart S T)
    (r : List (V×V)) (hr : ∀ e∈r,e.1≠e.2) :
    oneTipApart (linkMatch S r) (linkMatch T r) := by
  induction r generalizing S T with
  | nil => exact h
  | cons e r ih =>
    exact ih (linkMatchStep_one_tip h e (hr e (List.mem_cons_self))) (fun q hq=>hr q (List.mem_cons_of_mem _ hq))

theorem oneTipApart_abs_card {S T : Finset V} (h : oneTipApart S T) :
    |(S.card:ℝ)-(T.card:ℝ)|=1 := by
  rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · have hC : (S.erase v).card+1=S.card := card_erase_add_one hv
    have hC' : ((S.erase v).card:ℝ)+1=(S.card:ℝ) := by exact_mod_cast hC
    rw [show (S.card:ℝ)-((S.erase v).card:ℝ)=1 by linarith,abs_one]
  · have hC : (T.erase v).card+1=T.card := card_erase_add_one hv
    have hC' : ((T.erase v).card:ℝ)+1=(T.card:ℝ) := by exact_mod_cast hC
    rw [show ((T.erase v).card:ℝ)-(T.card:ℝ)= -1 by linarith,abs_neg,abs_one]

theorem linkMatch_one_tip_card (S : Finset V) (v : V)
    (r : List (V×V)) (hr : ∀ e∈r,e.1≠e.2) :
    |((linkMatch S r).card:ℝ)-((linkMatch (S.erase v) r).card:ℝ)|≤1 := by
  by_cases hv : v∈S
  · exact (oneTipApart_abs_card (linkMatch_one_tip (Or.inl ⟨v,hv,rfl⟩) r hr)).le
  · simp [erase_eq_of_notMem hv]

theorem linkMatch_two_tip_card (S : Finset V) (u v : V)
    (r : List (V×V)) (hr : ∀ e∈r,e.1≠e.2) :
    |((linkMatch S r).card:ℝ)-((linkMatch ((S.erase u).erase v) r).card:ℝ)|≤2 := by
  have hu := linkMatch_one_tip_card S u r hr
  have hv := linkMatch_one_tip_card (S.erase u) v r hr
  have hh := abs_add_le (((linkMatch S r).card:ℝ)-((linkMatch (S.erase u) r).card:ℝ))
    (((linkMatch (S.erase u) r).card:ℝ)-((linkMatch ((S.erase u).erase v) r).card:ℝ))
  rw [show (((linkMatch S r).card:ℝ)-((linkMatch (S.erase u) r).card:ℝ))+
    (((linkMatch (S.erase u) r).card:ℝ)-((linkMatch ((S.erase u).erase v) r).card:ℝ))=
    ((linkMatch S r).card:ℝ)-((linkMatch ((S.erase u).erase v) r).card:ℝ) by ring] at hh
  linarith only [hh,hu,hv]

end JSP960.BookPrivateCavity.SameM.DegreeEnergy
