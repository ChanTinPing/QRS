module

public import CriticalQuerySeededReferenceGeometry
public import CriticalQuerySupercriticalWarningLocal
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeLiteralBirths (R : Finset V) (x : Finset V→Bool) (s : RefFIFOState V) (v : V) : List V :=
  referenceRowBirthList x v s.found (R.erase v).toList

omit [Fintype V] in
theorem native_seeded_one_literal_row
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (g : RefFIFOState V→Prop) (x : Finset V→Bool) (i : ℕ) (v : V) (Q : List V)
    (hQ : (seededReferenceState R roots g x i).queue=v::Q)
    (hg : g (seededReferenceState R roots g x i)) :
    let s := seededReferenceState R roots g x i
    let b := nativeLiteralBirths R x s v
    seededReferenceState R roots g x (i+1)=
      ⟨s.found∪b.toFinset,Q++b,none,insert v s.processed⟩ := by
  dsimp only
  let s := seededReferenceState R roots g x i
  have hs := seededReferenceState_clean R roots hRoots hND g x i
  have hV : v∈s.found := by
    change v∈(seededReferenceState R roots g x i).found
    rw [hs.all,hQ]
    simp
  have ht : 1+(R.erase v).toList.length+1=R.card+1 := by
    rw [length_toList,card_erase_of_mem (hs.found hV)]
    have hpos := card_pos.mpr ⟨v,hs.found hV⟩
    omega
  have hs' : s=⟨s.found,v::Q,none,s.processed⟩ := by
    change s=(⟨s.found,v::Q,none,s.processed⟩:RefFIFOState V)
    have hnone : s.scan=none := hs.scan
    rw [←hQ,←hnone]
  have hg' : seededReferenceAdvance R g s=R.card+1 := by
    unfold seededReferenceAdvance
    rw [show s.queue=v::Q from hQ]
    exact if_pos ⟨hg,List.cons_ne_nil _ _⟩
  rw [seededReferenceState_next,hg']
  unfold seededReferenceFIFO nativeLiteralBirths
  rw [reference_birth_run_eq]
  have hrow := reference_row_finish_from_queue R [] (R.card+1) (Nat.lt_succ_self _)
    x s.found s.processed Q v hs.found hV
  dsimp only at hrow
  rwa [ht,←hs'] at hrow

theorem native_seeded_one_literal_found
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (g : RefFIFOState V→Prop) (x : Finset V→Bool) (i : ℕ) (v : V) (Q : List V)
    (hQ : (seededReferenceState R roots g x i).queue=v::Q)
    (hg : g (seededReferenceState R roots g x i)) :
    let s := seededReferenceState R roots g x i
    (seededReferenceState R roots g x (i+1)).found=
      s.found∪nativePeelNeighbours (referenceRosterGraph R x) v := by
  dsimp only
  let s := seededReferenceState R roots g x i
  have hs := seededReferenceState_clean R roots hRoots hND g x i
  have hv : v∈s.found := by
    change v∈(seededReferenceState R roots g x i).found
    rw [hs.all,hQ]
    simp
  rw [native_seeded_one_literal_row R roots hRoots hND g x i v Q hQ hg]
  change s.found∪(nativeLiteralBirths R x s v).toFinset=_
  rw [nativeLiteralBirths,reference_row_ordinary_candidate R s.found x v hv]
  ext u
  simp only [mem_union,mem_filter,mem_sdiff,nativePeelNeighbours,mem_univ,true_and]
  change (u∈s.found ∨ ((u∈R ∧ u∉s.found) ∧ x {v,u}=true)) ↔
    (u∈s.found ∨ (v∈R ∧ u∈R ∧ v≠u ∧ x {v,u}=true))
  by_cases hu : u∈s.found
  · simp [hu]
  · have hne : v≠u := fun h=>hu (h ▸ hv)
    simp [hu,hne,hs.found hv]

#print axioms native_seeded_one_literal_row
#print axioms native_seeded_one_literal_found
end
end JSP960.CriticalQuery.FixedSample

