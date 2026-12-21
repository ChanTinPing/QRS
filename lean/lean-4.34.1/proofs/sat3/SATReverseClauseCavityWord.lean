module

public import SATEnergyActualNamedWordWorld
public import SATReverseActualEdgeCavityRead
@[expose] public section

/-! A named clause word can be read deterministically from the
two complete forward marked variable halves and the fixed reverse
finite bare report+bit. The three original signs and the original
entry index are explicit. This read does not demand a full reverse
bare tape or the two latent bits already compressed by the incoming
conjunction. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev ClauseHalfSnapshot (d : ℕ) := ((k : Fin (d+1))→BareShape k.val)×Bool

def clauseHalfSnapshot (d : ℕ) (a : WholeHalf) (m : MarkedPath) : ClauseHalfSnapshot d :=
  (fun k=>readBareShape k.val (a k.val),rootWarning m)

def clauseNativeSnapshots (d : ℕ) (w : LiteralEdgeWorld) : LiteralTriple (ClauseHalfSnapshot d) :=
  (clauseHalfSnapshot d w.1.1 w.2.1,
    clauseHalfSnapshot d w.1.2.1 w.2.2.1,
    clauseHalfSnapshot d w.1.2.2 w.2.2.2)

def literalBack {A : Type} (i : Fin 3) (s : LiteralTriple A) : LiteralTriple A :=
  if i.val=0 then s else if i.val=1 then (s.2.1,s.1,s.2.2) else (s.2.1,s.2.2,s.1)

theorem literalBack_front {A : Type} (i : Fin 3) (s : LiteralTriple A) :
    literalBack i (literalFront i s)=s := by
  unfold literalBack literalFront
  split
  · rfl
  · split <;> rfl

theorem clauseNativeSnapshots_front (d : ℕ) (i : Fin 3) (w : LiteralEdgeWorld) :
    clauseNativeSnapshots d (literalClauseFront i w)=literalFront i (clauseNativeSnapshots d w) := by
  unfold literalClauseFront clauseNativeSnapshots literalFront
  split
  · rfl
  · split <;> rfl

def snapshotEdgeReport (d : ℕ) (s : LiteralTriple (ClauseHalfSnapshot d)) : LiteralEdgeReport d :=
  (fun k=>(s.1.1 k,s.2.1.1 k,s.2.2.1 k),s.1.2,s.2.1.2 && s.2.2.2)

theorem snapshotEdgeReport_actual (d : ℕ) (w : LiteralEdgeWorld) :
    snapshotEdgeReport d (clauseNativeSnapshots d w)=literalEdgeReport d w := rfl

def snapshotSignedWord (d : ℕ) (s : LiteralTriple (ClauseHalfSnapshot d)) (sign : Fin 3→Bool) :
    CountedReport (SignedLiteralEdgeReport d) :=
  ⟨3, fun j => (sign j,snapshotEdgeReport d (literalFront j s))⟩

theorem snapshotSignedWord_actual (d : ℕ) (w : SignedClauseWorld) :
    snapshotSignedWord d (clauseNativeSnapshots d w.1) w.2=actualClauseSignedWord d w := by
  unfold snapshotSignedWord actualClauseSignedWord
  congr 1
  funext j
  rw [← clauseNativeSnapshots_front,snapshotEdgeReport_actual]
  rfl

def clauseWordFromCavityAt (d : ℕ) (i : Fin 3) (parent : ClauseHalfSnapshot d)
    (z : ClauseRecord×(Fin 3→Bool)) : AtWordPort (SignedLiteralEdgeReport d) :=
  ⟨snapshotSignedWord d (literalBack i
    (parent,clauseHalfSnapshot d z.1.1.1 z.1.2.1,clauseHalfSnapshot d z.1.1.2 z.1.2.2)) z.2,i⟩

theorem clauseHalfSnapshot_measurable (d : ℕ) : Measurable
    (fun p : WholeHalf×MarkedPath => clauseHalfSnapshot d p.1 p.2) :=
  (Measurable.of_eval (fun k : Fin (d+1) =>
    ((readBareShape_measurable k.val).comp (measurable_pi_apply k.val)).comp measurable_fst)).prodMk
    (rootWarning_measurable.comp measurable_snd)

theorem clauseWordFromCavityAt_measurable (d : ℕ) (i : Fin 3) (parent : ClauseHalfSnapshot d) :
    Measurable (clauseWordFromCavityAt d i parent) := by
  let f := fun z : ClauseRecord×(Fin 3→Bool) =>
    (clauseHalfSnapshot d z.1.1.1 z.1.2.1,clauseHalfSnapshot d z.1.1.2 z.1.2.2,z.2)
  have h1 : Measurable (fun z : ClauseRecord×(Fin 3→Bool) => (z.1.1.1,z.1.2.1)) :=
    ((measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have h2 : Measurable (fun z : ClauseRecord×(Fin 3→Bool) => (z.1.1.2,z.1.2.2)) :=
    (measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  let g : ClauseHalfSnapshot d×ClauseHalfSnapshot d×(Fin 3→Bool)→AtWordPort (SignedLiteralEdgeReport d) :=
    fun z=>⟨snapshotSignedWord d (literalBack i (parent,z.1,z.2.1)) z.2.2,i⟩
  exact (measurable_of_countable g).comp (((clauseHalfSnapshot_measurable d).comp h1).prodMk
    (((clauseHalfSnapshot_measurable d).comp h2).prodMk measurable_snd))

private theorem clauseAtWordPort_ext {X : Type} {w z : AtWordPort X}
    (h : w.1=z.1) (hi : w.2.val=z.2.val) : w=z := by
  rcases w with ⟨w,j⟩
  rcases z with ⟨z,k⟩
  change w=z at h
  cases h
  exact congrArg (fun l : Fin w.1 => (⟨w,l⟩ : AtWordPort X)) (Fin.ext hi)

theorem clauseWordFromCavityAt_actual (d : ℕ) (i : Fin 3) (w : SignedClauseWorld) :
    let p := clauseNativeSnapshots d (literalClauseFront i w.1)
    let z := (bipartiteSplit (literalClauseFront i w.1)).2
    clauseWordFromCavityAt d i p.1 (z,w.2)=actualClauseNamedRead d (w,i.val) := by
  have hS : clauseNativeSnapshots d (literalClauseFront i w.1)=literalFront i (clauseNativeSnapshots d w.1) :=
    clauseNativeSnapshots_front d i w.1
  let p := clauseNativeSnapshots d (literalClauseFront i w.1)
  change (⟨snapshotSignedWord d (literalBack i p) w.2,i⟩ : AtWordPort (SignedLiteralEdgeReport d))=_
  have hB : literalBack i p=clauseNativeSnapshots d w.1 := by
    dsimp only [p]
    rw [hS,literalBack_front]
  rw [hB]
  unfold actualClauseNamedRead readNamedPhysicalPort
  have hi : i.val<(actualClauseSignedWord d w).1 := i.isLt
  rw [dite_eq_left hi]
  exact clauseAtWordPort_ext (snapshotSignedWord_actual d w) rfl

theorem clauseParentSnapshot_fixed (d : ℕ) (w : LiteralEdgeWorld) {q : LiteralEdgeReport d}
    (hq : literalEdgeReport d w=q) :
    (clauseNativeSnapshots d w).1=(fun k=>(q.1 k).1,q.2.1) := by
  subst q
  rfl

#print axioms clauseWordFromCavityAt_measurable
#print axioms clauseWordFromCavityAt_actual
#print axioms clauseParentSnapshot_fixed
end Response.SATModel.ReverseReport

