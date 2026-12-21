module

public import BookJointSurvivalClockCoordinates
@[expose] public section

/-! List coordinates are exactly the distinct retained physical
priorities. An actual witness places them in a strict time chamber. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual Timeline PhysicalInvocation

abbrev BirthLog.chainRootType {m : ℕ} (L : BirthLog m) (marks : Finset Edge) :=
  {r : Edge // r ∈ roots (L.asResourceForest.chainForest marks).nodes
    (L.asResourceForest.chainForest marks).parent}

abbrev BirthLog.clockCoord {m : ℕ} (L : BirthLog m) (marks : Finset Edge) (ty : Fin m → Offer) :=
  Σ r : L.chainRootType marks, Fin (L.clockChains marks ty r.val).length

noncomputable def BirthLog.physicalCoordinate {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    (ty : Fin m → Offer) (a : L.clockCoord marks ty) : Offer :=
  (L.clockChains marks ty a.1.val).get a.2

theorem BirthLog.physicalCoordinate_injective {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i) :
    Function.Injective (L.physicalCoordinate M ty) := by
  rintro ⟨r,i⟩ ⟨q,j⟩ h
  have hr : L.physicalCoordinate M ty ⟨r,i⟩ ∈ L.clockChains M ty r.val :=
    List.get_mem _ i
  have hq : L.physicalCoordinate M ty ⟨q,j⟩ ∈ L.clockChains M ty q.val :=
    List.get_mem _ j
  have he : r = q := by
    by_contra hn
    have hn' : r.val ≠ q.val := fun hh => hn (Subtype.ext hh)
    exact (List.disjoint_left.mp (L.clockChains_disjoint M ty hTy r.property q.property hn'))
      hr (h.symm ▸ hq)
  subst q
  have hp := (List.Nodup.get_inj_iff (L.clockChains_nodup M ty hTy r.val)).mp h
  change i = j at hp
  subst j
  rfl

theorem BirthLog.physicalCoordinate_range {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) :
    Set.range (L.physicalCoordinate M ty) = (↑(L.retainedBirthTypes M ty) : Set Offer) := by
  classical
  ext T
  constructor
  · rintro ⟨⟨r,i⟩,rfl⟩
    have hm : L.physicalCoordinate M ty ⟨r,i⟩ ∈ L.clockChains M ty r.val := List.get_mem _ i
    obtain ⟨k,hk,he,_⟩ := L.clockChains_via_birth M ty hm
    exact Finset.mem_image.mpr ⟨k,hk,he⟩
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨r,hr,he⟩ := L.all_retained_clock_covered M ty hk
    obtain ⟨i,hi,hg⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨⟨r,hr⟩,⟨i,hi⟩⟩,hg⟩

theorem BirthLog.clock_coordinate_card {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i) :
    Fintype.card (L.clockCoord M ty) = (L.retainedBirths M).card := by
  classical
  let g : L.clockCoord M ty → {T // T ∈ L.retainedBirthTypes M ty} := fun a =>
    ⟨L.physicalCoordinate M ty a,by
      have hh : L.physicalCoordinate M ty a ∈ Set.range (L.physicalCoordinate M ty) := ⟨a,rfl⟩
      rwa [L.physicalCoordinate_range] at hh⟩
  have hBij : Function.Bijective g := by
    constructor
    · intro i j h
      exact L.physicalCoordinate_injective M ty hTy (congrArg Subtype.val h)
    · intro t
      have h0 : t.val ∈ Set.range (L.physicalCoordinate M ty) := by
        rw [L.physicalCoordinate_range]
        exact t.property
      obtain ⟨a,h⟩ := h0
      exact ⟨a,Subtype.ext h⟩
  calc
    _ = Fintype.card {T // T ∈ L.retainedBirthTypes M ty} := Fintype.card_congr (Equiv.ofBijective g hBij)
    _ = (L.retainedBirthTypes M ty).card := Fintype.card_coe _
    _ = _ := Finset.card_image_of_injective _ (L.birthType_injective ty hTy)

namespace Timeline

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

noncomputable def actualBirthTypes (seen : Finset ℕ) (full : List (Action C O))
    (i : Fin (firstIntroductions seen (timelineVisits P full)).length) : Offer :=
  ((firstIntroductions seen (timelineVisits P full)).get i).face

omit [LinearOrder V] in
theorem actualBirthTypes_host
    {seen : Finset ℕ} {full : List (Action C O)} (h : Chronology P seen full)
    (i : Fin (firstIntroductions seen (timelineVisits P full)).length) :
    actualBirthTypes P seen full i ∈ os := by
  let v := (firstIntroductions seen (timelineVisits P full)).get i
  have hv : v ∈ firstIntroductions seen (timelineVisits P full) := List.get_mem _ _
  obtain ⟨u,w,c,o,hs,hV,_⟩ := firstIntro_actual_birth P hv
  have hf := ((hs ▸ h : Chronology P seen (u++Action.invoke c o::w)).at_invoke P).1
  change v.face ∈ os
  rw [hV,(visit_spec P hf).1]
  exact (P.sound c o hf).1

theorem actual_clock_coordinates_strict
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (prio : Offer → V) (rootTime : V)
    (hClock : ∀ c o, Action.invoke c o ∈ full → prio (P.kind o) < actualCut P prio rootTime c) :
    let L := h.birthLog P hHost hCanon hSeed
    let M := L.repairMarks offers
    let birthType := actualBirthTypes P seen full
    ∀ r : L.chainRootType M,
      StrictAnti (fun k : Fin (L.clockChains M birthType r.val).length =>
        prio (L.physicalCoordinate M birthType ⟨r,k⟩)) := by
  intro L M ty r
  let T := L.asResourceForest.chainForest M
  have hTy (i) : faceVerts (ty i) = L.birthVertices i :=
    PivotVisit.verts _
  have hOrder : ∀ e f, T.step e f →
      prio (L.resourceType ty f) < prio (L.resourceType ty e) := by
    intro e f hStep
    exact h.actual_repair_chain_clock_step P hHost hc hCanon hSeed hEnabled hRoots
      offers hOffer prio rootTime hClock e f _ _ hStep
      (L.resourceType_owned_on_chain M ty hTy hStep.1)
      (L.resourceType_owned_on_chain M ty hTy hStep.2.1)
  have hh := T.pathComponent_clock_order (fun _ h => L.asResourceForest.chain_degree_at_most_one M h)
    ((L.retainedBirths M).image (L.clockRepresentative M)) r.val (prio ∘ L.resourceType ty) hOrder
  have hp : ((L.clockChains M ty r.val).map prio).Pairwise (· > ·) := by
    simpa only [BirthLog.clockChains,List.map_map] using hh
  rw [List.pairwise_iff_getElem] at hp
  intro i j hij
  have he := hp i.val j.val (by simp) (by simp) hij
  simpa [BirthLog.physicalCoordinate] using he

end Timeline
end JSP960.BookJointSurvival
