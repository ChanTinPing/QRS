module

public import CriticalQuerySupercriticalLiteralRow
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_seeded_layer_batch
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (x : Finset V→Bool) (i : ℕ) (L Q : List V)
    (hQ : (seededReferenceState R roots (fun _=>True) x i).queue=L++Q) :
    let s := seededReferenceState R roots (fun _=>True) x i
    let t := seededReferenceState R roots (fun _=>True) x (i+L.length)
    t.found=s.found∪L.toFinset.biUnion (nativePeelNeighbours (referenceRosterGraph R x)) ∧
      t.processed=s.processed∪L.toFinset := by
  dsimp only
  induction L generalizing i Q with
  | nil => simp
  | cons v L ih =>
    let s := seededReferenceState R roots (fun _=>True) x i
    let z := seededReferenceState R roots (fun _=>True) x (i+1)
    let b := nativeLiteralBirths R x s v
    have hQ' : s.queue=v::(L++Q) := hQ
    have hRow := native_seeded_one_literal_row R roots hRoots hND (fun _=>True) x i v (L++Q) hQ' trivial
    have hNext : z.queue=L++(Q++b) := by
      change z=⟨s.found∪b.toFinset,(L++Q)++b,none,insert v s.processed⟩ at hRow
      rw [hRow]
      simp [List.append_assoc]
    obtain ⟨hFound,hP⟩ := ih (i+1) (Q++b) hNext
    have hF := native_seeded_one_literal_found R roots hRoots hND (fun _=>True) x i v (L++Q) hQ' trivial
    change z.found=s.found∪nativePeelNeighbours (referenceRosterGraph R x) v at hF
    have hProc : z.processed=insert v s.processed := congrArg RefFIFOState.processed hRow
    have hi : i+(v::L).length=i+1+L.length := by simp; omega
    rw [hi,hFound,hP]
    change (z.found∪_=_ ∧ z.processed∪_=_)
    rw [hF,hProc]
    simp only [List.toFinset_cons,biUnion_insert]
    constructor <;> ext u <;> simp only [mem_union,mem_insert] <;> tauto

def nativeSeededLayerTime (R : Finset V) (roots : List V) (x : Finset V→Bool) : ℕ→ℕ
  | 0 => 0
  | t+1 =>
    let i := nativeSeededLayerTime R roots x t
    i+(seededReferenceState R roots (fun _=>True) x i).queue.length

theorem native_seeded_layers_exact
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (x : Finset V→Bool) (t : ℕ) :
    let i := nativeSeededLayerTime R roots x t
    (seededReferenceState R roots (fun _=>True) x i).found=
      nativePeelBall (referenceRosterGraph R x) t roots.toFinset ∧
    (seededReferenceState R roots (fun _=>True) x
      (nativeSeededLayerTime R roots x (t+1))).processed=
      nativePeelBall (referenceRosterGraph R x) t roots.toFinset := by
  dsimp only
  induction t with
  | zero =>
    have hB := native_seeded_layer_batch R roots hRoots hND x 0 roots [] (by simp [seededReferenceState,seededReferenceTime,AnchoredExposure.run,seededReferenceStart])
    change _=roots.toFinset ∧
      (seededReferenceState R roots (fun _=>True) x (0+roots.length)).processed=roots.toFinset
    constructor
    · rfl
    · simpa [seededReferenceState,seededReferenceTime,AnchoredExposure.run,seededReferenceStart] using hB.2
  | succ t ih =>
    let G := referenceRosterGraph R x
    let i := nativeSeededLayerTime R roots x t
    let j := nativeSeededLayerTime R roots x (t+1)
    let s := seededReferenceState R roots (fun _=>True) x i
    let z := seededReferenceState R roots (fun _=>True) x j
    let B := nativePeelBall G t roots.toFinset
    have hB := native_seeded_layer_batch R roots hRoots hND x i s.queue [] (by simp [s])
    change z.found=s.found∪s.queue.toFinset.biUnion (nativePeelNeighbours G) ∧
      z.processed=s.processed∪s.queue.toFinset at hB
    have hS := seededReferenceState_clean R roots hRoots hND (fun _=>True) x i
    have hZ := seededReferenceState_clean R roots hRoots hND (fun _=>True) x j
    have hf : s.found=B := ih.1
    have hInv : z.processed∪z.queue.toFinset=z.found := hZ.all.symm
    have hTarget : z.found=nativePeelExpand G B := by
      rw [hB.1,nativePeelExpand,←hf]
      apply Subset.antisymm
      · intro u hu
        rcases mem_union.mp hu with hu|hu
        · exact mem_union_left _ hu
        · obtain ⟨v,hv,hvu⟩ := mem_biUnion.mp hu
          have hv' : v∈s.found := by
            change v∈(seededReferenceState R roots (fun _=>True) x i).found
            rw [hS.all]
            exact mem_union_right _ hv
          exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv',hvu⟩)
      intro u hu
      rcases mem_union.mp hu with hu|hu
      · exact mem_union_left _ hu
      · obtain ⟨v,hv,hvu⟩ := mem_biUnion.mp hu
        change v∈(seededReferenceState R roots (fun _=>True) x i).found at hv
        rw [hS.all,union_comm] at hv
        rcases mem_union.mp hv with hv|hv
        · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hvu⟩)
        · have hE : RefFIFOEdgeInvariant R x s := by
            let t' := seededReferenceTime R roots (fun _=>True) x i
            have hs' : s=(referenceFIFO R [] (R.card+1)).run x t' (seededReferenceStart roots) :=
              reference_birth_run_eq R [] (R.card+1) t' x (seededReferenceStart roots)
            rw [hs']
            exact referenceFIFO_run_edgeInvariant R [] (R.card+1) t' x (seededReferenceStart roots)
              (by simp [seededReferenceStart,RefFIFOInventory]) (by simp [seededReferenceStart,RefFIFOEdgeInvariant])
          have hAdj : G.Adj v u := (mem_filter.mp hvu).2
          exact mem_union_left _ (hE.1 v hv u hAdj.2.1 hAdj.2.2.1.symm hAdj.2.2.2)
    have hExp : nativePeelBall G (t+1) roots.toFinset=nativePeelExpand G B := by
      rw [nativePeelBall,Function.iterate_succ_apply']
      rfl
    have hB' := native_seeded_layer_batch R roots hRoots hND x j z.queue [] (by simp [z])
    refine ⟨hTarget.trans hExp.symm,?_⟩
    change (seededReferenceState R roots (fun _=>True) x (j+z.queue.length)).processed=_
    exact hB'.2.trans (hInv.trans (hTarget.trans hExp.symm))

#print axioms native_seeded_layers_exact
end
end JSP960.CriticalQuery.FixedSample

