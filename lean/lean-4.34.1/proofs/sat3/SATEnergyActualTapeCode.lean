module

public import SATEnergyMeasurableTapeShape
public import Mathlib.Data.Finset.Preimage
@[expose] public section

/-!
# One countable exact code for every physical boundary shape

A report is the finite set of addresses whose bit is one. Zero bits
are recovered from the separately retained bare shape. Erasing the
last generation just filters the true-address set by path length.
-/
noncomputable section
open scoped Classical
open Finset
namespace Response.SATModel.EnergyBridge

abbrev TrueAddressCode := Finset TapeAddress

def subAddressCode (a : HalfAddress) (S : TrueAddressCode) : TrueAddressCode :=
  S.preimage (List.cons a) List.cons_injective.injOn

@[simp] theorem mem_subAddressCode (a : HalfAddress) (S : TrueAddressCode) (l : TapeAddress) :
    l ∈ subAddressCode a S ↔ a::l ∈ S :=
  mem_preimage

def tapeChild (d : ℕ) (p : WholeHalf) (t : PhysicalTape (d+1) p)
    (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) : PhysicalTape d (actualChild p s i b) := by
  cases s
  · cases b
    · exact (t.2.2 i).1
    · exact (t.2.2 i).2
  · cases b
    · exact (t.2.1 i).1
    · exact (t.2.1 i).2

def tapeAt : (d : ℕ) → (p : WholeHalf) → PhysicalTape d p → TapeAddress → Bool
  | 0,_,v,[] => v
  | 0,_,_,_::_ => false
  | _+1,_,v,[] => v.1
  | d+1,p,v,a::l =>
    if h : a.2.1 < (actualArm p a.1).1 then
      tapeAt d (wholeChild a p) (tapeChild d p v a.1 ⟨a.2.1,h⟩ a.2.2) l
    else false

def decodeTape : (d : ℕ) → (p : WholeHalf) → TrueAddressCode → PhysicalTape d p
  | 0,_,S => decide ([] ∈ S)
  | d+1,p,S => (decide ([] ∈ S),
    (fun i => (decodeTape d (actualChild p true i false) (subAddressCode (true,i.val,false) S),
      decodeTape d (actualChild p true i true) (subAddressCode (true,i.val,true) S))),
    (fun i => (decodeTape d (actualChild p false i false) (subAddressCode (false,i.val,false) S),
      decodeTape d (actualChild p false i true) (subAddressCode (false,i.val,true) S))))

theorem tapeChild_decode (d : ℕ) (p : WholeHalf) (S : TrueAddressCode)
    (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) :
    tapeChild d p (decodeTape (d+1) p S) s i b =
      decodeTape d (actualChild p s i b) (subAddressCode (s,i.val,b) S) := by
  cases s <;> cases b <;> rfl

theorem tapeAt_decode (d : ℕ) (p : WholeHalf) (S : TrueAddressCode) (a : TapeAddress)
    (ha : a ∈ boundedAddresses d p) :
    tapeAt d p (decodeTape d p S) a = decide (a ∈ S) := by
  induction d generalizing p S a with
  | zero =>
    have he : a = [] := mem_singleton.mp ha
    subst a
    rfl
  | succ d ih =>
    cases a with
    | nil => rfl
    | cons a l =>
      have hh := (cons_mem_boundedAddresses d p a l).mp ha
      rw [tapeAt,dite_eq_left hh.1,tapeChild_decode]
      rcases a with ⟨s,i,b⟩
      let j : Fin (actualArm p s).1 := ⟨i,hh.1⟩
      change tapeAt d (actualChild p s j b)
        (decodeTape d (actualChild p s j b) (subAddressCode (s,i,b) S)) l = decide ((s,i,b)::l ∈ S)
      exact (ih (actualChild p s j b) _ l hh.2).trans (by simp only [mem_subAddressCode])

def tapeCode (d : ℕ) (p : WholeHalf) (v : PhysicalTape d p) : TrueAddressCode :=
  (boundedAddresses d p).filter (fun a => tapeAt d p v a = true)

theorem tapeCode_decode (d : ℕ) (p : WholeHalf) (S : TrueAddressCode) :
    tapeCode d p (decodeTape d p S) = boundedAddresses d p ∩ S := by
  ext a
  simp only [tapeCode,mem_filter,mem_inter]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha,of_decide_eq_true ((tapeAt_decode d p S a ha).symm.trans hb)⟩
  · rintro ⟨ha,hb⟩
    exact ⟨ha,(tapeAt_decode d p S a ha).trans (decide_eq_true hb)⟩

theorem tapeAt_ext (d : ℕ) (p : WholeHalf) (u v : PhysicalTape d p)
    (h : ∀ a ∈ boundedAddresses d p,tapeAt d p u a = tapeAt d p v a) : u = v := by
  induction d generalizing p with
  | zero => exact h [] (nil_mem_boundedAddresses 0 p)
  | succ d ih =>
    have hroot : u.1 = v.1 := h [] (nil_mem_boundedAddresses (d+1) p)
    have hc (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) :
        tapeChild d p u s i b = tapeChild d p v s i b := by
      apply ih
      intro l hl
      have hm : (s,i.val,b)::l ∈ boundedAddresses (d+1) p :=
        (cons_mem_boundedAddresses d p (s,i.val,b) l).mpr ⟨i.isLt,hl⟩
      have hh := h _ hm
      rw [tapeAt,tapeAt,dite_eq_left i.isLt,dite_eq_left i.isLt] at hh
      exact hh
    exact Prod.ext hroot (Prod.ext
      (funext (fun i => Prod.ext (hc true i false) (hc true i true)))
      (funext (fun i => Prod.ext (hc false i false) (hc false i true))))

theorem tapeCode_injective (d : ℕ) (p : WholeHalf) : Function.Injective (tapeCode d p) := by
  intro u v h
  apply tapeAt_ext
  intro a ha
  have hh := congrArg (fun S : TrueAddressCode => a ∈ S) h
  simp only [tapeCode,mem_filter,ha,true_and] at hh
  exact Bool.eq_iff_iff.mpr (Iff.of_eq hh)

theorem decodeTape_code (d : ℕ) (p : WholeHalf) (u : PhysicalTape d p) :
    decodeTape d p (tapeCode d p u) = u := by
  apply tapeCode_injective d p
  rw [tapeCode_decode]
  exact inter_eq_right.mpr (filter_subset _ _)

theorem tapeChild_drop (d : ℕ) (p : WholeHalf) (t : PhysicalTape (d+2) p)
    (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) :
    tapeChild d p (dropPhysicalTape (d+1) p t) s i b =
      dropPhysicalTape d (actualChild p s i b) (tapeChild (d+1) p t s i b) := by
  cases s <;> cases b <;> rfl

theorem tapeAt_drop (d : ℕ) (p : WholeHalf) (v : PhysicalTape (d+1) p) (a : TapeAddress)
    (ha : a ∈ boundedAddresses d p) :
    tapeAt d p (dropPhysicalTape d p v) a = tapeAt (d+1) p v a := by
  induction d generalizing p a with
  | zero =>
    have he : a = [] := mem_singleton.mp ha
    subst a
    rfl
  | succ d ih =>
    cases a with
    | nil => rfl
    | cons a l =>
      have hh := (cons_mem_boundedAddresses d p a l).mp ha
      rw [tapeAt,tapeAt,dite_eq_left hh.1,dite_eq_left hh.1,tapeChild_drop]
      exact ih _ _ _ hh.2

theorem mem_next_boundedAddresses (d : ℕ) (p : WholeHalf) (a : TapeAddress) :
    a ∈ boundedAddresses d p ↔ a ∈ boundedAddresses (d+1) p ∧ a.length ≤ d := by
  induction d generalizing p a with
  | zero =>
    change a ∈ ({[]} : Finset TapeAddress) ↔ a ∈ boundedAddresses 1 p ∧ a.length ≤ 0
    rw [mem_singleton]
    constructor
    · rintro rfl
      exact ⟨nil_mem_boundedAddresses 1 p,le_rfl⟩
    · exact fun h => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.2)
  | succ d ih =>
    cases a with
    | nil => simp
    | cons a l =>
      rw [cons_mem_boundedAddresses,cons_mem_boundedAddresses,ih]
      simp only [List.length_cons,Nat.succ_le_succ_iff,and_assoc]

def trimAddressCode (d : ℕ) (S : TrueAddressCode) : TrueAddressCode :=
  S.filter (fun a => a.length ≤ d)

theorem tapeCode_drop (d : ℕ) (p : WholeHalf) (v : PhysicalTape (d+1) p) :
    tapeCode d p (dropPhysicalTape d p v) = trimAddressCode d (tapeCode (d+1) p v) := by
  ext a
  simp only [tapeCode,trimAddressCode,mem_filter]
  constructor
  · rintro ⟨ha,hv⟩
    have ht := (mem_next_boundedAddresses d p a).mp ha
    exact ⟨⟨ht.1,(tapeAt_drop d p v a ha).symm.trans hv⟩,ht.2⟩
  · rintro ⟨⟨ha,hv⟩,hL⟩
    have h := (mem_next_boundedAddresses d p a).mpr ⟨ha,hL⟩
    exact ⟨h,(tapeAt_drop d p v a h).trans hv⟩

#print axioms tapeCode_injective
#print axioms tapeCode_decode
#print axioms tapeCode_drop
end Response.SATModel.EnergyBridge