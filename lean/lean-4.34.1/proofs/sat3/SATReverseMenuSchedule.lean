module

public import SATReverseShapePrice
@[expose] public section

/-! Every lawful address length has its own menu, and lengths exceeding
the radius are charged zero. The cost comparison itself permits *all*
lengths; it does not stop when a first large degree occurs. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev LevelMenu (n : ℕ) := Σ I : Type,AddressMenu n I

def emptyLevel (n : ℕ) : LevelMenu n :=
  ⟨Empty,⟨Empty.elim,(fun i=>Empty.elim i),Empty.elim⟩⟩

def evenLevel (n d : ℕ) : LevelMenu n :=
  if h : d≤n then
    (Nat.sub_add_cancel h) ▸ (⟨_,evenMenu (n-d) d⟩ : LevelMenu (n-d+d))
  else emptyLevel n

def oddLevel (n d : ℕ) : LevelMenu n :=
  if h : d+1≤n then
    (Nat.sub_add_cancel h) ▸ (⟨_,oddMenu (n-(d+1)) d⟩ : LevelMenu (n-(d+1)+(d+1)))
  else emptyLevel n

def menuAt (n r : ℕ) : LevelMenu n :=
  if r%2=0 then evenLevel n (r/2) else oddLevel n (r/2)

theorem menuAt_even (n d : ℕ) : menuAt n (2*d)=evenLevel n d := by
  rw [menuAt,ite_eq_left (by omega),show 2*d/2=d by omega]

theorem menuAt_odd (n d : ℕ) : menuAt n (2*d+1)=oddLevel n d := by
  rw [menuAt,ite_eq_right (by omega),show (2*d+1)/2=d by omega]

theorem evenLevel_of_add (k d : ℕ) :
    evenLevel (k+d) d=⟨_,evenMenu k d⟩ := by
  unfold evenLevel
  rw [dite_eq_left (by omega)]
  have hx (u : ℕ) (he : u+d=k+d) :
      (he ▸ (⟨_,evenMenu u d⟩ : LevelMenu (u+d)) : LevelMenu (k+d))=⟨_,evenMenu k d⟩ := by
    have hu := Nat.add_right_cancel he
    subst u
    rfl
  exact hx (k+d-d) (Nat.sub_add_cancel (by omega))

theorem oddLevel_of_add (k d : ℕ) :
    oddLevel (k+(d+1)) d=⟨_,oddMenu k d⟩ := by
  unfold oddLevel
  rw [dite_eq_left (by omega)]
  have hx (u : ℕ) (he : u+(d+1)=k+(d+1)) :
      (he ▸ (⟨_,oddMenu u d⟩ : LevelMenu (u+(d+1))) : LevelMenu (k+(d+1)))=⟨_,oddMenu k d⟩ := by
    have hu := Nat.add_right_cancel he
    subst u
    rfl
  exact hx (k+(d+1)-(d+1)) (Nat.sub_add_cancel (by omega))

def billAt (n r : ℕ) (g : AddressMenu.Tax n) :=
  ∑' a,(menuAt n r).2.toll g a

theorem emptyLevel_toll (n : ℕ) (g : AddressMenu.Tax n) :
    (∑' a,(emptyLevel n).2.toll g a)=0 := by
  simp [emptyLevel,AddressMenu.toll]

theorem billAt_even_live (k d : ℕ) (g : AddressMenu.Tax (k+d)) :
    billAt (k+d) (2*d) g=∑' a,(evenMenu k d).toll g a := by
  rw [billAt,menuAt_even,evenLevel_of_add]

theorem billAt_odd_live (k d : ℕ) (g : AddressMenu.Tax (k+(d+1))) :
    billAt (k+(d+1)) (2*d+1) g=∑' a,(oddMenu k d).toll g a := by
  rw [billAt,menuAt_odd,oddLevel_of_add]

theorem billAt_even_empty {n d : ℕ} (h : ¬ d≤n) (g : AddressMenu.Tax n) :
    billAt n (2*d) g=0 := by
  rw [billAt,menuAt_even,evenLevel,dite_eq_right h,emptyLevel_toll]

theorem billAt_odd_empty {n d : ℕ} (h : ¬ d+1≤n) (g : AddressMenu.Tax n) :
    billAt n (2*d+1) g=0 := by
  rw [billAt,menuAt_odd,oddLevel,dite_eq_right h,emptyLevel_toll]

#print axioms billAt_even_live
#print axioms billAt_odd_live
end Response.SATModel.ReverseReport
