module

public import BookPrivateCavitySameMStaticChordTrace
public import Mathlib.LinearAlgebra.Matrix.Trace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

def hostWalkEnd (N : V→Finset V) (k : ℕ) (x y : V) : Finset (List V) :=
  (fixedStartHostWalk N k x).filter (fun w => w.getLast?=some y)

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_head (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) : w.head?=some x := by
  cases h <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_cons_last (N : V→Finset V) {k : ℕ} {x : V} {w : List V} (a : V)
    (h : IsHostWalkFrom N k x w) : (a::w).getLast?=w.getLast? := by
  cases h <;> simp

omit [Fintype V] in
theorem hostWalkEnd_succ (N : V→Finset V) (k : ℕ) (x y : V) :
    hostWalkEnd N (k+1) x y=(N x).biUnion (fun z => (hostWalkEnd N k z y).image (List.cons x)) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw,hy⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz,hz'⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz'
    have hWalk := (fixedStartHostWalk_spec N k z t).mp ht
    rw [hostWalk_cons_last N x hWalk] at hy
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hy⟩,rfl⟩⟩
  · intro hw
    obtain ⟨z,hz,hz'⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨ht,hy⟩ := Finset.mem_filter.mp ht
    have hWalk := (fixedStartHostWalk_spec N k z t).mp ht
    have hw : x::t∈fixedStartHostWalk N (k+1) x :=
      (fixedStartHostWalk_spec N _ _ _).mpr (.next hz hWalk)
    exact Finset.mem_filter.mpr ⟨hw,(hostWalk_cons_last N x hWalk).trans hy⟩

omit [Fintype V] in
theorem hostWalkEnd_card_succ (N : V→Finset V) (k : ℕ) (x y : V) :
    (hostWalkEnd N (k+1) x y).card = ∑ z∈N x,(hostWalkEnd N k z y).card := by
  rw [hostWalkEnd_succ,Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun z _ => ?_
    exact Finset.card_image_of_injective _ (fun u v h => (List.cons.inj h).2)
  · intro z _ z' _ hzz'
    refine Finset.disjoint_left.mpr fun w h h' => hzz' ?_
    obtain ⟨t,ht,hw⟩ := Finset.mem_image.mp h
    obtain ⟨t',ht',hw'⟩ := Finset.mem_image.mp h'
    have htSame := (List.cons.inj (hw.trans hw'.symm)).2
    have tZ := hostWalk_head N ((fixedStartHostWalk_spec N k z t).mp ((Finset.mem_filter.mp ht).1))
    have tZ' := hostWalk_head N ((fixedStartHostWalk_spec N k z' t').mp ((Finset.mem_filter.mp ht').1))
    rw [htSame,tZ'] at tZ
    exact (Option.some.inj tZ).symm

def frozenAdjMatrix (N : V→Finset V) : Matrix V V ℕ := fun x y => if y∈N x then 1 else 0

theorem hostWalkEnd_card_pow (N : V→Finset V) (k : ℕ) (x y : V) :
    (hostWalkEnd N k x y).card=(frozenAdjMatrix N ^ k) x y := by
  induction k generalizing x with
  | zero =>
      by_cases h : x=y
      · subst y
        simp [hostWalkEnd,fixedStartHostWalk,Finset.filter_singleton,Matrix.one_apply]
      · simp [hostWalkEnd,fixedStartHostWalk,Finset.filter_singleton,h,Matrix.one_apply]
  | succ k ih =>
      rw [pow_succ',Matrix.mul_apply,hostWalkEnd_card_succ]
      simp_rw [ih,frozenAdjMatrix]
      have hp (z : V) :
          (if z∈N x then (1:ℕ) else 0)*(frozenAdjMatrix N^k) z y =
            if z∈N x then (frozenAdjMatrix N^k) z y else 0 := by split <;> simp
      change (∑ z∈N x,(frozenAdjMatrix N^k) z y) =
        ∑ z,(if z∈N x then (1:ℕ) else 0)*(frozenAdjMatrix N^k) z y
      simp_rw [hp,←Finset.sum_filter]
      congr 1
      ext z
      simp

theorem frozenClosedWalk_count_trace (N : V→Finset V) (k : ℕ) :
    (∑ x,(frozenClosedWalk N k x).card)=Matrix.trace (frozenAdjMatrix N ^ k) := by
  unfold Matrix.trace
  exact Finset.sum_congr rfl (fun x _ => hostWalkEnd_card_pow N k x x)

theorem frozenChord_count_trace (N : V→Finset V) (k : ℕ) :
    (∑ x,(closedChordWitness N k x).card)≤Matrix.trace (frozenAdjMatrix N ^ (k+2)) := by
  rw [←frozenClosedWalk_count_trace]
  exact Finset.sum_le_sum fun x _ => closedChordWitness_le_trace N k x

end JSP960.BookPrivateCavity.SameM
