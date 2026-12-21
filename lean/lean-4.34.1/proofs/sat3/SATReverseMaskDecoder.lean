module

public import SATReversePhysicalMenus
@[expose] public section

/-! The bare skeleton and the named address are recoverable from the
uncensored record; the remaining cut law is blind to the censored leaves.
This holds for individual records, without measurable-choice assumptions. -/
noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def stripShape (k : ℕ) : (d : ℕ) → BareShape (k+d) → BareShape d
  | 0,_ => ()
  | d+1,p => Prod.map
    (rawRead (Prod.map (stripShape k d) (stripShape k d)))
    (rawRead (Prod.map (stripShape k d) (stripShape k d))) p

theorem stripShape_left (k d : ℕ) (s : BareShape d) (v : ShapeLeaves d s → BareShape k) :
    stripShape k d (cutBareShape k d s v)=s := by
  induction d with
  | zero => cases s; rfl
  | succ d ih =>
    obtain ⟨⟨m,s⟩,⟨n,t⟩⟩ := s
    simp [stripShape,cutBareShape,rawRead,ih]

theorem pairSide_injective : Function.Injective pairSide := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem slot_digit_injective {d : ℕ} {s : BareShape (d+1)} {i j : ShapeSlot d s}
    (h : (i.1,i.2.1.val)=(j.1,j.2.1.val)) (hp : pairSide i.2.2=pairSide j.2.2) : i=j := by
  obtain ⟨a,l,b⟩:=i
  obtain ⟨c,r,e⟩:=j
  have hb : b=e := pairSide_injective hp
  obtain ⟨rfl,hr⟩ := Prod.mk.inj h
  have hl : l=r := Fin.ext hr
  subst r
  subst e
  rfl

theorem evenAddress_injective (d : ℕ) (s : BareShape d) : Function.Injective (evenAddress d s) := by
  induction d with
  | zero => intro i j _; cases i; cases j; rfl
  | succ d ih =>
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rw [evenAddress,evenAddress] at h
    obtain ⟨hd,he⟩ := List.cons.inj h
    obtain ⟨ht,hf⟩ := List.cons.inj he
    have hij : i=j := slot_digit_injective (d:=d) (s:=s) hd ht
    subst j
    have hab : a=b := ih _ hf
    subst b
    rfl

theorem oddAddress_injective (d : ℕ) (s : BareShape (d+1)) : Function.Injective (oddAddress d s) := by
  induction d with
  | zero =>
    rintro ⟨a,l⟩ ⟨b,r⟩ h
    rw [oddAddress,oddAddress] at h
    obtain ⟨ha,hr⟩ := Prod.mk.inj (List.cons.inj h).1
    change a=b at ha
    subst b
    have hl : l=r := Fin.ext hr
    subst r
    rfl
  | succ d ih =>
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rw [oddAddress,oddAddress] at h
    obtain ⟨hd,he⟩ := List.cons.inj h
    obtain ⟨ht,hf⟩ := List.cons.inj he
    have hij : i=j := slot_digit_injective (d:=d+1) (s:=s) hd ht
    subst j
    have hab : a=b := ih _ hf
    subst b
    rfl

#print axioms evenAddress_injective
#print axioms oddAddress_injective
end Response.SATModel.ReverseReport
