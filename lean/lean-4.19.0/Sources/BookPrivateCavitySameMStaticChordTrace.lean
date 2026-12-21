module

public import BookPrivateCavitySameMStaticPathRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem hostWalk_oneMore (N : V→Finset V) {k : ℕ} {x y z : V} {w : List V}
    (hw : IsHostWalkFrom N k x w) (hy : w.getLast?=some y) (hz : z∈N y) :
    IsHostWalkFrom N (k+1) x (w++[z]) := by
  induction hw with
  | zero a =>
      have h : a=y := by simpa using hy
      subst y
      exact .next hz (.zero z)
  | @next k a b t hab ht ih =>
      have htne : t ≠ [] := by
        have h := hostWalk_length N ht
        intro e
        simp [e] at h
      have hlast : t.getLast?=some y := by
        cases t with
        | nil => contradiction
        | cons c l => simpa using hy
      exact .next hab (ih hlast)

def frozenClosedWalk (N : V→Finset V) (k : ℕ) (x : V) : Finset (List V) :=
  (fixedStartHostWalk N k x).filter (fun w => w.getLast?=some x)

variable [Fintype V]

def closedChordWitness (N : V→Finset V) (k : ℕ) (x : V) : Finset (List V×V) :=
  ((fixedStartHostWalk N k x) ×ˢ Finset.univ).filter
    (fun wz => ∃ y, wz.1.getLast?=some y ∧ wz.2∈N y ∧ x∈N wz.2)

theorem closedChordWitness_le_trace (N : V→Finset V) (k : ℕ) (x : V) :
    (closedChordWitness N k x).card≤(frozenClosedWalk N (k+2) x).card := by
  let f : List V×V → List V := fun wz => wz.1++[wz.2,x]
  apply Finset.card_le_card_of_injOn f
  · intro wz h
    obtain ⟨h₁,⟨y,hy,hz,hx⟩⟩ := Finset.mem_filter.mp h
    have hw := (fixedStartHostWalk_spec N k x wz.1).mp (Finset.mem_product.mp h₁).1
    have hw' := hostWalk_oneMore N hw hy hz
    have hlast : (wz.1++[wz.2]).getLast?=some wz.2 := by simp [List.getLast?_append]
    have hw'' := hostWalk_oneMore N hw' hlast hx
    have hw''' : IsHostWalkFrom N (k+2) x (f wz) := by simpa [f,List.append_assoc] using hw''
    exact Finset.mem_filter.mpr ⟨(fixedStartHostWalk_spec N (k+2) x _).mpr hw''',
      by simp [f,List.getLast?_append]⟩
  · intro p hp q hq h
    have hpw := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hqw := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    have hplen := hostWalk_length N ((fixedStartHostWalk_spec N k x _).mp hpw)
    have hqlen := hostWalk_length N ((fixedStartHostWalk_spec N k x _).mp hqw)
    have htake := congrArg (List.take (k+1)) h
    have hp1 : List.take (k+1) (f p)=p.1 := by rw [←hplen]; exact List.take_left
    have hq1 : List.take (k+1) (f q)=q.1 := by rw [←hqlen]; exact List.take_left
    have heq : p.1=q.1 := hp1.symm.trans (htake.trans hq1)
    have hafter : p.1++[p.2,x]=p.1++[q.2,x] := by change p.1++[p.2,x]=q.1++[q.2,x] at h; rwa [←heq] at h
    have htail : [p.2,x]=[q.2,x] := List.append_cancel_left hafter
    exact Prod.ext heq (by simpa using congrArg List.head? htail)

end JSP960.BookPrivateCavity.SameM
