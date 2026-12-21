module

public import CriticalQueryActualLateNativeCyclicPGWCanonical
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

def nativePGWRingBlock (offset l : ℕ) : Finset (ℕ×ℕ) :=
  (range l).biUnion (fun j=>{(offset+j,offset+(j+1)%l),(offset+(j+1)%l,offset+j)})

theorem native_pgw_ring_block_mem (o l x y : ℕ) :
    (x,y)∈nativePGWRingBlock o l ↔
      ∃ j<l, (x=o+j ∧ y=o+(j+1)%l) ∨ (y=o+j ∧ x=o+(j+1)%l) := by
  simp only [nativePGWRingBlock,mem_biUnion,mem_range,mem_insert,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,h|h⟩
    · exact ⟨j,hj,Or.inl h⟩
    · exact ⟨j,hj,Or.inr ⟨h.2,h.1⟩⟩
  · rintro ⟨j,hj,h|h⟩
    · exact ⟨j,hj,Or.inl h⟩
    · exact ⟨j,hj,Or.inr ⟨h.2,h.1⟩⟩

theorem native_pgw_ring_endpoints (o l x y : ℕ) (h : (x,y)∈nativePGWRingBlock o l) :
    o≤x ∧ x<o+l ∧ o≤y ∧ y<o+l := by
  obtain ⟨j,hj,h|h⟩ := (native_pgw_ring_block_mem o l x y).mp h <;>
    have hm := Nat.mod_lt (j+1) (Nat.zero_lt_of_lt hj) <;> omega

theorem native_pgw_seed_bounds (o : ℕ) (ls : List ℕ) (x y : ℕ)
    (h : (x,y)∈nativeCyclicCanonicalSeedPairs o ls) :
    o≤x ∧ x<o+ls.sum ∧ o≤y ∧ y<o+ls.sum := by
  induction ls generalizing o with
  | nil => simp [nativeCyclicCanonicalSeedPairs] at h
  | cons l ls ih =>
    change (x,y)∈nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) ls at h
    simp only [List.sum_cons]
    rcases mem_union.mp h with h|h
    · have hb := native_pgw_ring_endpoints o l x y h
      omega
    · have hb := ih (o+l) h
      omega

theorem native_pgw_seed_ring_inside (o : ℕ) (ls : List ℕ) (a : ℕ) (l : ℕ) (b : List ℕ)
    (pre : List ℕ) (hls : ls=pre++l::b) (ha : a=o+pre.sum) (x y : ℕ)
    (hx : a≤x) (hx' : x<a+l) (hy : a≤y) (hy' : y<a+l) :
    (x,y)∈nativeCyclicCanonicalSeedPairs o ls ↔ (x,y)∈nativePGWRingBlock a l := by
  subst ls
  induction pre generalizing o a with
  | nil =>
    have hEq : a=o := by simpa using ha
    subst a
    change (x,y)∈nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) b ↔ _
    rw [mem_union]
    constructor
    · rintro (h|h)
      · exact h
      · have hb := native_pgw_seed_bounds (o+l) b x y h
        omega
    · exact Or.inl
  | cons f fs ih =>
    change (x,y)∈nativePGWRingBlock o f∪nativeCyclicCanonicalSeedPairs (o+f) (fs++l::b) ↔ _
    have hA : a=(o+f)+fs.sum := by simp only [List.sum_cons] at ha; omega
    rw [mem_union,ih (o+f) a hA hx hx' hy hy']
    constructor
    · rintro (h|h)
      · have hh := native_pgw_ring_endpoints o f x y h
        omega
      · exact h
    · exact Or.inr

private theorem native_pgw_succ_val {m : ℕ} (hm : 3≤m) (i : Fin (m+1)) :
    (i+1).val=(i.val+1)%(m+1) := by
  rw [Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (show 1<m+1 by omega)]

/-- Each contiguous nominal block is a genuine chordless ring in any canvas
whose adjacency on its labels equals the canonical seed edges there. -/
theorem native_pgw_ring_chordless {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (o m : ℕ) (hm : 3≤m) (e : Fin (m+1)↪V)
    (hAdj : ∀ i j,G.Adj (e i) (e j) ↔
      (o+i.val,o+j.val)∈nativePGWRingBlock o (m+1)) :
    forestChordlessCycleSupport G (univ.image e) := by
  refine ⟨m,by omega,e,?_,?_,rfl⟩
  · intro i
    apply (hAdj i (i+1)).mpr
    apply (native_pgw_ring_block_mem _ _ _ _).mpr
    exact ⟨i.val,i.isLt,Or.inl ⟨rfl,congrArg (o+·) (native_pgw_succ_val hm i)⟩⟩
  · intro i j hj
    obtain ⟨b,hb,h|h⟩ := (native_pgw_ring_block_mem _ _ _ _).mp ((hAdj i j).mp hj)
    · left
      have hbi : b=i.val := by omega
      rw [hbi] at h
      apply Fin.ext
      rw [native_pgw_succ_val hm]
      omega
    · right
      have hbj : b=j.val := by omega
      rw [hbj] at h
      have hh : i=j+1 := by
        apply Fin.ext
        rw [native_pgw_succ_val hm]
        omega
      rw [hh,add_sub_cancel_right]

#print axioms native_pgw_ring_chordless
end
end JSP960.CriticalQuery.FixedSample
