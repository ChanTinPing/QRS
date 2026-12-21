module

public import SATReverseMaskDecoder
@[expose] public section

/-! At a legal address the comparison uses exactly the advertised
conditional probability. Equality holds even when the two *original*
records have different masses. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem AddressMenu.read_match {n : ℕ} {I : Type} (M : AddressMenu n I)
    (hu : ∀ i j,M.shape i=M.shape j → M.code i=M.code j → i=j) (i : I) :
    (M.read (M.shape i) (M.code i)).law=(M.cell i).law := by
  have h : ∃ j,M.shape j=M.shape i ∧ M.code j=M.code i := ⟨i,rfl,rfl⟩
  rw [read,dite_eq_left h,cast_cell_read]
  rw [hu _ _ h.choose_spec.1 h.choose_spec.2]

theorem evenMenu_unique (k d : ℕ) (i j : EvenEvent k d)
    (hs : (evenMenu k d).shape i=(evenMenu k d).shape j)
    (hc : (evenMenu k d).code i=(evenMenu k d).code j) : i=j := by
  obtain ⟨s,i,v⟩:=i
  obtain ⟨t,j,w⟩:=j
  change cutBareShape k d s v = cutBareShape k d t w at hs
  have he := congrArg (stripShape k d) hs
  rw [stripShape_left,stripShape_left] at he
  subst t
  have hw : v=w := cutBareShape_injective k d s hs
  have hj : i=j := evenAddress_injective d s hc
  subst w
  subst j
  rfl

theorem oddMenu_unique (k d : ℕ) (i j : OddEvent k d)
    (hs : (oddMenu k d).shape i=(oddMenu k d).shape j)
    (hc : (oddMenu k d).code i=(oddMenu k d).code j) : i=j := by
  obtain ⟨s,i,v⟩:=i
  obtain ⟨t,j,w⟩:=j
  change cutBareShape k (d+1) s v = cutBareShape k (d+1) t w at hs
  have he := congrArg (stripShape k (d+1)) hs
  rw [stripShape_left,stripShape_left] at he
  subst t
  have hw : v=w := cutBareShape_injective k (d+1) s hs
  have hj : i=j := oddAddress_injective d s hc
  subst w
  subst j
  rfl

theorem evenMenu_blind (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s)
    (v w : ShapeLeaves d s → BareShape k) (h : ∀ l,l≠i→v l=w l) :
    ((evenMenu k d).read (cutBareShape k d s v) (evenAddress d s i)).law=
      ((evenMenu k d).read (cutBareShape k d s w) (evenAddress d s i)).law :=
  ((evenMenu k d).read_match (evenMenu_unique k d) ⟨s,i,v⟩).trans
    ((BareConcealment.single_same_visible k d s v w i h).trans
      ((evenMenu k d).read_match (evenMenu_unique k d) ⟨s,i,w⟩).symm)

theorem oddMenu_blind (k d : ℕ) (s : BareShape (d+1)) (i : OddLeafAddress d s)
    (v w : ShapeLeaves (d+1) s → BareShape k)
    (h : ∀ l,l≠oddLeafPair d s (i,false)→l≠oddLeafPair d s (i,true)→v l=w l) :
    ((oddMenu k d).read (cutBareShape k (d+1) s v) (oddAddress d s i)).law=
      ((oddMenu k d).read (cutBareShape k (d+1) s w) (oddAddress d s i)).law :=
  ((oddMenu k d).read_match (oddMenu_unique k d) ⟨s,i,v⟩).trans
    ((BareConcealment.joint_same_visible k (d+1) s v w _ _ h).trans
      ((oddMenu k d).read_match (oddMenu_unique k d) ⟨s,i,w⟩).symm)

#print axioms evenMenu_blind
#print axioms oddMenu_blind
end Response.SATModel.ReverseReport
