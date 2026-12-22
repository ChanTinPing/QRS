module

public import CriticalQuerySeededReferenceDiscovery
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def seededReferenceReachSet (R S : Finset V) (x : Finset V→Bool) : Finset V :=
  R.filter (seededReachPath x R S)

theorem seeded_reference_found_subset_reach (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (gate : RefFIFOState V→Prop) (x : Finset V→Bool) (i : ℕ) :
    (seededReferenceState R roots gate x i).found⊆seededReferenceReachSet R roots.toFinset x := by
  intro v hv
  exact mem_filter.mpr ⟨(seededReferenceState_clean R roots hRoots hND gate x i).found hv,
    seeded_reference_reached_connected_to_seed R roots hRoots hND gate x i v hv⟩

theorem seeded_reference_completed_exact_reach (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (gate : RefFIFOState V→Prop) (x : Finset V→Bool) (i : ℕ)
    (h : (seededReferenceState R roots gate x i).queue=[]) :
    (seededReferenceState R roots gate x i).found=seededReferenceReachSet R roots.toFinset x := by
  apply le_antisymm (seeded_reference_found_subset_reach R roots hRoots hND gate x i)
  intro u hu
  have hStart : roots.toFinset⊆(seededReferenceState R roots gate x i).found :=
    (seededReferenceFIFO R).discovered_mono x _ (seededReferenceStart roots)
  have hScan := (seededReferenceState_clean R roots hRoots hND gate x i).scan
  exact seeded_reach_closed_contains hStart (seeded_reference_reached_closed R roots gate i x h hScan)
    (mem_filter.mp hu).2

theorem seeded_reference_small_reach_finishes (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (T H : ℕ) (hHT : H≤T) (x : Finset V→Bool)
    (hReach : (seededReferenceReachSet R roots.toFinset x).card≤H) :
    (seededReferenceState R roots (seededReferenceCapGate T) x H).queue=[] := by
  let g := seededReferenceCapGate (V:=V) T
  let st (i : ℕ) := seededReferenceState R roots g x i
  have hBound (i : ℕ) : (st i).found.card≤H :=
    (card_le_card (seeded_reference_found_subset_reach R roots hRoots hND g x i)).trans hReach
  have hFull (i : ℕ) : (st i).queue≠[]→(st i).processed.card=i := by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hQ
      have hQ' : (st i).queue≠[] := by
        intro he
        have hNo : ¬(g (st i) ∧ (st i).queue≠[]) := fun h=>h.2 he
        have hE : st (i+1)=st i := by
          unfold st
          rw [seededReferenceState_next]
          exact congrArg (fun t=>(seededReferenceFIFO R).run x t (st i))
            (ite_eq_right hNo : seededReferenceAdvance R g (st i)=0)
        exact hQ (hE ▸ he)
      obtain ⟨v,Q,he⟩ := List.exists_cons_of_ne_nil hQ'
      have hg : g (st i) := (hBound i).trans hHT
      have hPop := seeded_reference_pop_full R roots hRoots hND g x i v Q hg he
      have hs := seededReferenceState_clean R roots hRoots hND g x i
      have hNo : v∉(st i).processed := fun h=>disjoint_left.mp hs.disjoint h (by simp [st,he])
      have hP : (st (i+1)).processed=insert v (st i).processed := congrArg RefFIFOState.processed hPop
      rw [hP,card_insert_of_notMem hNo,ih hQ']
  change (st H).queue=[]
  by_contra hN
  obtain ⟨v,Q,he⟩ := List.exists_cons_of_ne_nil hN
  have hs := seededReferenceState_clean R roots hRoots hND g x H
  have hSize := hBound H
  have hh : (st H).found=(st H).processed∪(st H).queue.toFinset := hs.all
  rw [hh,card_union_of_disjoint (seededReferenceState_clean R roots hRoots hND g x H).disjoint,hFull H hN] at hSize
  have hp : 0<(st H).queue.toFinset.card := card_pos.mpr ⟨v,by simp [he]⟩
  exact (Nat.not_lt_of_le hSize) (Nat.lt_add_of_pos_right hp)

#print axioms seeded_reference_small_reach_finishes
end
end JSP960.CriticalQuery.FixedSample
