module

public import TrueFourCycleActualMixedSupportCap
public import BookJointSurvivalShapeClockOrder
@[expose] public section

/-! The fixed visible shape carries a strict *lexicographic* order:
source job order first, real raw time second. Splitting by creation
job yields genuine ordered clock chains; comparing times across jobs
is never used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

def mixedLexClock {V : Type*} (job : Offer → ℕ) (clock : Offer → V)
    (T : Offer) : ℕᵒᵈ ×ₗ V :=
  toLex (OrderDual.toDual (job T),clock T)

theorem mixedLexClock_lt_iff {V : Type*} [LinearOrder V]
    (job : Offer → ℕ) (clock : Offer → V) (A B : Offer) :
    mixedLexClock job clock B < mixedLexClock job clock A ↔
      job A < job B ∨ job A = job B ∧ clock B < clock A := by
  unfold mixedLexClock
  rw [Prod.Lex.toLex_lt_toLex]
  change job A < job B ∨ job B = job A ∧ clock B < clock A ↔ _
  rw [eq_comm (a := job B) (b := job A)]

set_option maxHeartbeats 1700000 in
theorem actual_mixed_decoded_lex_clock_order
    {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ)
    (Js : List (MixedJob O C V))
    (roots : Set C) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hRoot : ∀ J ∈ Js, (P.data J.root).parent = none)
    (prio : MixedJob O C V → Offer → V) (hPrio : ∀ J ∈ Js, J.get = prio J ∘ P.kind)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (ty : Fin (mixedPhysicalBirths P k seen Js).length → Offer) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    let M := L.repairMarks offers
    (∀ i, faceVerts (ty i) = L.birthVertices i) →
    (∀ i, L.parent i false ≤ L.parent i true) →
    ∀ (F : LabelledPlane (Edge ⊕ Fin (mixedPhysicalBirths P k seen Js).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) →
      ∀ (tag : Offer → ℕ) (t : Offer → V),
        (∀ i, tag (ty i) = mixedBirthJobTag P k seen Js i) →
        (∀ i, t (ty i) = clockAtPhysicalBirthJob P k seen Js prio i (ty i)) →
        (F.mapNodes L.visibleShapeNode).shapeClockOrder M (mixedLexClock tag t) := by
  dsimp only
  let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
  let M := L.repairMarks offers
  intro hTy hOrient F hF tag t hTag hT
  apply (L.shapeClockOrder_iff M F hF hOrient ty hTy (mixedLexClock tag t)).mpr
  intro e f hStep
  have hE := L.resourceType_owned_on_chain M ty hTy hStep.1
  have hF' := L.resourceType_owned_on_chain M ty hTy hStep.2.1
  obtain ⟨i,b,rfl,_⟩ := hE
  obtain ⟨j,c,rfl,_⟩ := hF'
  have he : L.ownsType (bornResource L i b) (ty i) := ⟨i,b,rfl,hTy i⟩
  have hf : L.ownsType (bornResource L j c) (ty j) := ⟨j,c,rfl,hTy j⟩
  have hh := actual_mixed_repair_birth_pair_order P k seen Js roots hRootSet hSeen hRoot prio
    hPrio hHost hCanon seed hSeed hEnabled hRoots offers hOffer i j b c (ty i) (ty j) hStep he hf
  have hClock : mixedLexClock tag t (ty j) < mixedLexClock tag t (ty i) := by
    refine (mixedLexClock_lt_iff tag t (ty i) (ty j)).mpr ?_
    rcases lt_or_eq_of_le hh.1 with hlt | hEq
    · exact Or.inl ((hTag i).symm ▸ (hTag j).symm ▸ hlt)
    · exact Or.inr ⟨(hTag i).symm ▸ (hTag j).symm ▸ hEq,
        (hT i).symm ▸ (hT j).symm ▸ hh.2 hEq⟩
  exact (L.resourceType_born ty i b).symm ▸ (L.resourceType_born ty j c).symm ▸ hClock

set_option maxHeartbeats 950000 in
theorem decoded_mixed_job_piece_clock_order
    {m : ℕ} {V : Type*} [LinearOrder V] (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hF : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (tag : Offer → ℕ) (clock : Offer → V)
    (hLex : (F.mapNodes L.visibleShapeNode).shapeClockOrder M (mixedLexClock tag clock)) :
    ∀ (r : L.chainRootType M) (j : ℕ),
      ((L.clockChains M ty r.val).filter (fun T => decide (tag T = j))).Pairwise
        (fun A B => clock B < clock A) := by
  classical
  let T := L.asResourceForest.chainForest M
  have hOrd := (L.shapeClockOrder_iff M F hF hOrient ty hTy (mixedLexClock tag clock)).mp hLex
  intro r j
  have hPath := T.pathComponent_clock_order
    (fun _ h => L.asResourceForest.chain_degree_at_most_one M h)
    ((L.retainedBirths M).image (L.clockRepresentative M)) r.val
    (mixedLexClock tag clock ∘ L.resourceType ty) hOrd
  have hChain : ((L.clockChains M ty r.val).map (mixedLexClock tag clock)).Pairwise (· > ·) :=
    by simpa only [BirthLog.clockChains,List.map_map,T] using hPath
  rw [List.pairwise_map] at hChain
  have hSeg := hChain.sublist (List.filter_sublist
    (l := L.clockChains M ty r.val) (p := fun T => decide (tag T = j)))
  apply hSeg.imp_of_mem
  intro A B hA hB h
  have ha := of_decide_eq_true (List.mem_filter.mp hA).2
  have hb := of_decide_eq_true (List.mem_filter.mp hB).2
  have h₂ := (mixedLexClock_lt_iff tag clock A B).mp h
  rw [ha,hb] at h₂
  exact (h₂.resolve_left (lt_irrefl _)).2

end
end JSP960.TrueFourCycle

