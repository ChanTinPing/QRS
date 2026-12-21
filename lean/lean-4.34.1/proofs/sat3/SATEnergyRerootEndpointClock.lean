module

public import SATEnergyRerootClockHistory
@[expose] public section

/-!
# Exact endpoint cavity after stripping its tested parent incidence

A root's isolated read has the same labels and asks the same physical
queries as the child's port in its parent clause. Every support path
of that read stays in the child's own closed upward region.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def branchSidePort (b : Bool) : Fin 3 := if b then 2 else 1

theorem branchSidePort_ne_zero (b : Bool) : (branchSidePort b).val ≠ 0 := by
  cases b <;> decide

def branchParent (i : Fin 3) (a : HalfAddress) : PhysicalRootClause :=
  some ((i,[]),a.1,a.2.1)

theorem namedBranchEndpoint (i : Fin 3) (a : HalfAddress) :
    namedRootPort (branchParent i a) (branchSidePort a.2.2) = ((i,[a]),true) := by
  rcases a with ⟨s,n,b⟩
  cases b <;> rfl

theorem prefixMakes_root_endpoint (i : Fin 3) (a : HalfAddress) (v : PhysicalRootVariable)
    (s : Bool) (n : ℕ) (j : Fin 3) (b : Bool) :
    makesValue (some (v,s,n),j) (none,i) b ↔ makesValue
      (prefixRootPort a (some (v,s,n),j)) (branchParent i a,branchSidePort a.2.2) b := by
  unfold makesValue prefixRootPort
  rw [namedBranchEndpoint,prefixNamedPort]
  have hnot : prefixRootClause a (some (v,s,n)) ≠ branchParent i a := by
    simp [prefixRootClause,branchParent]
  constructor
  · rintro ⟨_,hv,hs⟩
    have h1 := congrArg (fun z : PhysicalRootVariable => z.1) hv
    have h2 := congrArg (fun z : PhysicalRootVariable => a::z.2) hv
    exact ⟨hnot,Prod.ext h1 h2,hs⟩
  · rintro ⟨_,hv,hs⟩
    have h1 := congrArg (fun z : PhysicalRootVariable => z.1) hv
    have h2 := congrArg (fun z : PhysicalRootVariable => z.2) hv
    change a :: (namedRootPort (some (v,s,n)) j).1.2 = a::[] at h2
    exact ⟨Option.some_ne_none _,Prod.ext h1 (List.cons.inj h2).2,hs⟩

theorem rerootRootQuery (w : RootClockWorld) (i : Fin 3) (a : HalfAddress)
    {p q : ActualHistory} (h : shiftedUpHistory a i p q) :
    trueCavityReq (rerootChildWorld w i a) p none i =
      trueCavityReq w q (branchParent i a) (branchSidePort a.2.2) := by
  let z := rerootChildWorld w i a
  let c := branchParent i a
  let j := branchSidePort a.2.2
  have hn : namedRootPort c j = ((i,[a]),true) := namedBranchEndpoint i a
  have hp : namedParentClause (namedRootPort none i).1 = none := rfl
  have hq : namedParentClause (namedRootPort c j).1 = c := by rw [hn]; rfl
  funext r b
  change trueCavityReq z p none i r b = trueCavityReq w q c j r b
  have hprop : trueProposal z (namedRootPort none i).1 r (frameBit (namedRootPort none i).2 b) =
      trueProposal w (namedRootPort c j).1 r (frameBit (namedRootPort c j).2 b) := by
    unfold trueProposal
    rw [hn]
    change ((z.2.1 (i,[]) r).1 = some (frameBit true b)) = _
    unfold z
    rw [rerootChild_rows]
  unfold trueCavityReq
  rw [hprop]
  congr 1
  apply propext
  constructor
  · rintro ⟨e,he,ht⟩
    have howner : isUpwardPort i e := makesValue_from_up e (none,i) b hp he
    refine ⟨prefixRootPort a e,?_,h e howner r ▸ ht⟩
    obtain ⟨v,s,n,hc,_,_⟩ := howner
    rcases e with ⟨ec,k⟩
    change ec = some (v,s,n) at hc
    subst ec
    exact (prefixMakes_root_endpoint i a v s n k b).mp he
  · rintro ⟨e,he,ht⟩
    have hu : (namedRootPort c j).1.1 = i := by rw [hn]
    have ho : isUpwardPort i e := hu ▸ makesValue_from_up e (c,j) b hq he
    have hu' : isScopedUpward i (InNamedBranch a) e := by
      refine ⟨ho,?_⟩
      rw [he.2.1,hn]
      exact ⟨[],rfl⟩
    obtain ⟨f,hf,rfl⟩ := prefixUpward_surj a i hu'
    refine ⟨f,?_,(h f hf r).symm ▸ ht⟩
    obtain ⟨v,s,n,hc,_,_⟩ := hf
    rcases f with ⟨fc,k⟩
    change fc = some (v,s,n) at hc
    subst fc
    exact (prefixMakes_root_endpoint i a v s n k b).mpr he

theorem rerootEndpointClock (w : RootClockWorld) (i : Fin 3) (a : HalfAddress)
    (hb : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i)
    (hi : ¬sceneIncoming w.1 (i,[a])) (ha : a.2.1 < (actualArm (tripleBareAt w.1.1 i) a.1).1)
    (L : ℕ) :
    trueCavityReq (rerootChildWorld w i a) (actualClockHistory (rerootChildWorld w i a) L) none i =
      trueCavityReq w (actualClockHistory w L) (branchParent i a) (branchSidePort a.2.2) :=
  rerootRootQuery w i a (rerootClockHistory w i a hb hi ha L)

#print axioms rerootRootQuery
#print axioms rerootEndpointClock
end Response.SATModel.EnergyBridge
