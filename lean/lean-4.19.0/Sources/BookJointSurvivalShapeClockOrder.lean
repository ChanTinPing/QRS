module

public import BookJointSurvivalActualDecoded
@[expose] public section

/-! The strict time constraints also depend only on the decoded physical
shape. A representative realization may therefore supply its convenient
chain-coordinate enumeration for every clock tape in the same event. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def LabelledPlane.shapeClockOrder {V : Type*} [LinearOrder V]
    (F : LabelledPlane PhysicalShapeNode) (M : Finset Edge) (prio : Offer → V) : Prop :=
  ∀ x ∈ F.visibleBirthList, ∀ y ∈ F.visibleBirthList, ∀ a b : Bool,
    F.visibleChainLink M (physicalBirthSpoke x a) (physicalBirthSpoke y b) →
    prio (shapeBirthOffer y) < prio (shapeBirthOffer x)

theorem BirthLog.shapeClockOrder_iff {m : ℕ} {Val : Type*} [LinearOrder Val]
    (L : BirthLog m) (M : Finset Edge) (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (prio : Offer → Val) :
    (F.mapNodes L.visibleShapeNode).shapeClockOrder M prio ↔
      ∀ e f, (L.asResourceForest.chainForest M).step e f →
        prio (L.resourceType ty f) < prio (L.resourceType ty e) := by
  let T := L.asResourceForest
  constructor
  · intro ho e f h
    have hE := (T.mem_chainNodes_iff M e).mp h.1
    have hF := (T.mem_chainNodes_iff M f).mp h.2.1
    obtain ⟨e',he'⟩ := Option.ne_none_iff_exists'.mp hE.2
    obtain ⟨f',hf'⟩ := Option.ne_none_iff_exists'.mp hF.2
    obtain ⟨i,a,rfl⟩ := L.has_birthCode_if_parent he'
    obtain ⟨j,b,rfl⟩ := L.has_birthCode_if_parent hf'
    have hi : i ∈ L.retainedBirths M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hE.1⟩
    have hj : j ∈ L.retainedBirths M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hF.1⟩
    have hLink := (L.visibleChainLink_iff M F hT _ _).mpr h
    have hRaw := ho _ ((L.visibleBirthList_mem M F hT _).mpr ⟨i,hi,rfl⟩)
      _ ((L.visibleBirthList_mem M F hT _).mpr ⟨j,hj,rfl⟩) a b
    rw [L.canonical_spoke_recovery i a (hOrient i),L.canonical_spoke_recovery j b (hOrient j),
      L.shapeBorn_offer_eq ty hTy hOrient i,L.shapeBorn_offer_eq ty hTy hOrient j] at hRaw
    simpa only [L.resourceType_born] using hRaw hLink
  · intro ho x hx y hy a b h
    obtain ⟨i,_,rfl⟩ := (L.visibleBirthList_mem M F hT _).mp hx
    obtain ⟨j,_,rfl⟩ := (L.visibleBirthList_mem M F hT _).mp hy
    rw [L.canonical_spoke_recovery i a (hOrient i),L.canonical_spoke_recovery j b (hOrient j),
      L.visibleChainLink_iff M F hT] at h
    rw [L.shapeBorn_offer_eq ty hTy hOrient i,L.shapeBorn_offer_eq ty hTy hOrient j]
    simpa only [L.resourceType_born] using ho _ _ h

theorem BirthLog.decoded_clock_chambers {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (prio : Offer → ℝ)
    (hOrder : (F.mapNodes L.visibleShapeNode).shapeClockOrder M prio) :
    ∀ r : L.chainRootType M,
      StrictMono (fun k : Fin (L.clockChains M ty r.val).length =>
        prio (L.increasingPhysicalCoordinate M ty ⟨r,k⟩)) := by
  intro r
  apply L.increasing_time_chamber M ty prio r
  let T := L.asResourceForest.chainForest M
  have hOrd := (L.shapeClockOrder_iff M F hT hOrient ty hTy prio).mp hOrder
  have hh := T.pathComponent_clock_order (fun _ h => L.asResourceForest.chain_degree_at_most_one M h)
    ((L.retainedBirths M).image (L.clockRepresentative M)) r.val (prio ∘ L.resourceType ty) hOrd
  have hp : ((L.clockChains M ty r.val).map prio).Pairwise (· > ·) := by
    simpa only [BirthLog.clockChains,List.map_map] using hh
  rw [List.pairwise_iff_getElem] at hp
  intro i j hij
  have he := hp i.val j.val (by simp) (by simp) hij
  simpa [BirthLog.physicalCoordinate] using he

namespace Timeline
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog PhysicalInvocation

theorem canonical_decoded_clock_order {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (prio : Offer → ℝ)
    (D : ℕ) (t : ℝ) (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hRootParent : ∀ c ∈ cs, (physicalCall c).parent = none)
    {xs zs : List (Action (Call Root g os B) (Address Root g os B))}
    (hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D t cs).1 = xs++zs)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := ((hPref ▸ timedBook_safe P₀ get D t cs seen hRoots : Chronology P₀ seen (xs++zs)).prefix P₀)
    let V := H.birthLog P₀ hHost hCanon hSeed
    let M := V.repairMarks offers
    ∀ (F : LabelledPlane (Edge ⊕ Fin (firstIntroductions seen (timelineVisits P₀ xs)).length)),
      (∀ x p, (x,p) ∈ F.entries none ↔
        x ∈ (V.bipartiteRetention M).nodes ∧ V.bipartiteParent x = p) →
      (F.mapNodes V.visibleShapeNode).shapeClockOrder M prio := by
  intro P₀ get hHost H V M F hF
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  apply (V.shapeClockOrder_iff M F hF hOrient (actualBirthType hinit seen xs) hTy prio).mpr
  have hc := (hPref ▸ timedBook_causal get catalog nextCall D t cs ({c | c ∈ cs},∅)
    (fun _ h => h) : Causal P₀.next ({c | c ∈ cs},∅) (xs++zs)).prefix
  have hCl := timedBook_invocation_cut P₀ prio t D cs hRootParent
  intro e f h
  exact H.actual_repair_chain_clock_step P₀ hHost hc hCanon hSeed hEnabled hRootSeed offers hO prio t
    (fun c o ho => hCl c o (hPref.symm ▸ List.mem_append_left _ ho)) e f _ _ h
    (V.resourceType_owned_on_chain M _ hTy h.1)
    (V.resourceType_owned_on_chain M _ hTy h.2.1)

end Timeline
end JSP960.BookJointSurvival
