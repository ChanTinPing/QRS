module

public import BookPrivateCavitySameMStaticTrueDegreeGateDistance
public import BookJointSurvivalRawClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*}

def degreeGateAddWalk (adj : I→Finset I) (P : List I) : Finset (List I) :=
  match P with
  | [] => ∅
  | u::P => (adj u).image fun t=>t::u::P

def degreeGateEndingWalks (adj : I→Finset I) (R : Finset I) : ℕ→Finset (List I)
  | 0=>R.image fun u=>[u]
  | k+1=>(degreeGateEndingWalks adj R k).biUnion (degreeGateAddWalk adj)

theorem degree_gate_addwalk_bound (adj : I→Finset I) (B : ℕ)
    (hAdj : ∀ u,(adj u).card≤B) (P : List I) : (degreeGateAddWalk adj P).card≤B := by
  cases P with
  | nil => simp [degreeGateAddWalk]
  | cons u P => exact card_image_le.trans (hAdj u)

theorem degree_gate_endingwalk_bound (adj : I→Finset I) (R : Finset I) (B : ℕ)
    (hAdj : ∀ u,(adj u).card≤B) (d : ℕ) :
    (degreeGateEndingWalks adj R d).card≤R.card*B^d := by
  induction d with
  | zero => simpa only [degreeGateEndingWalks,pow_zero,mul_one] using (card_image_le (s:=R) (f:=fun u=>[u]))
  | succ d ih =>
    calc
      _ ≤ ∑ P∈degreeGateEndingWalks adj R d,(degreeGateAddWalk adj P).card := card_biUnion_le
      _ ≤ ∑ _P∈degreeGateEndingWalks adj R d,B := sum_le_sum (fun P _=>degree_gate_addwalk_bound adj B hAdj P)
      _ = (degreeGateEndingWalks adj R d).card*B := by simp
      _ ≤ _ := by rw [pow_succ,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih

theorem degree_gate_endingwalk_complete (adj : I→Finset I) (R : Finset I) (P : List I) (d : ℕ)
    (hlen : P.length=d+1) (hChain : P.Chain' (fun u v=>u∈adj v))
    (hR : ∃ t∈P.getLast?,t∈R) : P∈degreeGateEndingWalks adj R d := by
  induction d generalizing P with
  | zero =>
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hlen
    exact mem_image_of_mem _ (by simpa using hR)
  | succ d ih =>
    cases P with
    | nil => simp at hlen
    | cons u P =>
      cases P with
      | nil => simp at hlen
      | cons v P =>
        have hTail := ih (v::P) (by simpa only [List.length_cons,Nat.succ.injEq] using hlen)
          hChain.tail (by simpa using hR)
        have hHead : u∈adj v := hChain.rel_head
        exact mem_biUnion.mpr ⟨v::P,hTail,mem_image.mpr ⟨u,hHead,rfl⟩⟩

theorem degree_gate_walk_length (adj : I→Finset I) (R : Finset I) (P : List I) (d : ℕ)
    (h : P∈degreeGateEndingWalks adj R d) : P.length=d+1 := by
  induction d generalizing P with
  | zero =>
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    rfl
  | succ d ih =>
    obtain ⟨Q,hQ,hPQ⟩ := mem_biUnion.mp h
    cases Q with
    | nil => simp [degreeGateAddWalk] at hPQ
    | cons u Q =>
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hPQ
      exact congrArg Nat.succ (ih (u::Q) hQ)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
