module

public import BookJointSurvivalGlobalRaw
@[expose] public section

/-! Global raw clock paths cover both the original eager-call cutoff
and every retained physical chain. Their adjacency bound uses only the
ordinary incident-triangle bound at the fixed host. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open Timeline InvocationProgram MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

abbrev OfferAdj (A B : Offer) : Prop := ∃ e ∈ faceEdges A, e ∈ faceEdges B

theorem catalogue_neighbor_card_le (os : List Offer) (B : ℕ)
    (h : ∀ e : Edge, (incidence os.toFinset e).card ≤ B) (a : OfferType os) :
    (adjNeighborhood (fun (x y : OfferType os) => OfferAdj x.val y.val) a).card ≤ 3*B := by
  classical
  let S := adjNeighborhood (fun (x y : OfferType os) => OfferAdj x.val y.val) a
  have hIn : S.image Subtype.val ⊆ (faceEdges a.val).biUnion (fun e => incidence os.toFinset e) := by
    intro b hb
    obtain ⟨c,hC,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨e,he,he'⟩ := (show OfferAdj a.val c.val by
      simpa [S,adjNeighborhood] using hC)
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨c.property,he'⟩⟩
  calc
    _ = (S.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := Finset.card_le_card hIn
    _ ≤ ∑ e ∈ faceEdges a.val,(incidence os.toFinset e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ faceEdges a.val, B := Finset.sum_le_sum fun e _ => h e
    _ = _ := by simp [faceEdges_card,mul_comm]

set_option maxHeartbeats 1000000 in
theorem global_offer_walk_mass (os : List Offer) (B : ℕ) (hB : 0 < B)
    (h : ∀ e : Edge, (incidence os.toFinset e).card ≤ B)
    (d : ℕ) (hd : 0 < d) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    PriorityClockLaw.clockMeasure μ {x : OfferType os → ℝ |
      rawOfferWalkWithin os.toFinset (physicalTapeExtend os x) d} ≤
      (((os.toFinset.card)*(3*B)^d : ℕ) : ℝ≥0∞) * (d.factorial : ℝ≥0∞)⁻¹ := by
  classical
  have hAdj := raw_adjacency_walk_mass μ (fun (x y : OfferType os) => OfferAdj x.val y.val)
    (B := 3*B) (by omega) (catalogue_neighbor_card_le os B h) d hd
  rw [Fintype.card_coe] at hAdj
  refine (measure_mono ?_).trans hAdj
  intro x hx
  obtain ⟨ls,hLen,hMem,hChain,hP⟩ := hx
  let funT : {T // T ∈ ls} → OfferType os := fun z => ⟨z.val,hMem z.val z.property⟩
  let zs := ls.attach.map funT
  have hProj : zs.map Subtype.val = ls := by
    simp [zs,funT,List.map_map,Function.comp_def]
  refine ⟨zs,by simpa only [List.length_map] using (congrArg List.length hProj).trans hLen,?_ ,?_⟩
  · rw [← hProj,List.isChain_map] at hChain
    exact hChain
  · rw [← hProj,List.pairwise_map] at hP
    simpa only [physicalTapeExtend_apply] using hP

namespace Timeline
open PhysicalInvocation
variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem invocation_path_is_offer_walk {c : C} {ls : List Offer}
    (h : invocationPath P.catalog P.kind P.next c ls) :
    (∀ T ∈ ls, T ∈ os) ∧ ls.IsChain OfferAdj := by
  induction ls generalizing c with
  | nil => simp
  | cons T l ih =>
    obtain ⟨o,ho,hT,hPath⟩ := h
    subst T
    obtain ⟨hMem,hChain⟩ := ih hPath
    refine ⟨?_,?_⟩
    · intro T he
      rcases List.mem_cons.mp he with rfl | hF
      · exact (P.sound c o ho).1
      · exact hMem T hF
    · cases l with
      | nil => simp
      | cons Q l =>
        obtain ⟨p,hp,hQ,_⟩ := hPath
        subst Q
        obtain ⟨e,hocus,hOffer⟩ := (P.sound (P.next o) p hp).2.2
        have he : e ∈ faceEdges (P.kind o) :=
          (Finset.mem_sdiff.mp (P.childFocus c o ho ▸ hocus)).1
        exact List.isChain_cons_cons.mpr ⟨⟨e,he,mem_faceEdges.mpr hOffer⟩,hChain⟩

theorem genuine_rawReach_excluded_by_offer_cap {V : Type*} [LinearOrder V] (prio : Offer → V)
    (d : ℕ) (c : C) (t : V) (hCap : ¬ rawOfferWalkWithin os.toFinset prio d) :
    ¬ RawReach (prio ∘ P.kind) P.catalog P.next d c t := by
  intro hR
  obtain ⟨ls,hl,hPath,hP,_⟩ := rawReach_encodes_ordered prio P.kind P.catalog P.next d c t hR
  obtain ⟨hIn,hAdj⟩ := invocation_path_is_offer_walk P hPath
  exact hCap ⟨ls,hl,(fun T hT => List.mem_toFinset.mpr (hIn T hT)),hAdj,hP⟩

end Timeline

theorem BirthLog.total_retained_under_raw_offer_cap {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (catalogue : Finset Offer) (hT : ∀ i, ty i ∈ catalogue) (prio : Offer → ℝ)
    (hClock : ∀ e f, (L.asResourceForest.chainForest M).step e f →
      prio (L.resourceType ty f) < prio (L.resourceType ty e))
    (d : ℕ) (hCap : ¬ rawOfferWalkWithin catalogue prio d) :
    (L.retainedBirths M).card ≤ 2*M.card*d := by
  classical
  have hK : Fintype.card (L.chainRootType M) ≤ 2*M.card := by
    rw [Fintype.card_coe]
    exact (L.asResourceForest.chain_count_le_cutpoints M).trans (L.asResourceForest.cutpoints_card_le M)
  rw [← L.clock_coordinate_card M ty hTy,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _r : L.chainRootType M, d := Finset.sum_le_sum fun r _ =>
      (L.chain_length_under_raw_offer_cap M ty hTy catalogue hT prio hClock d hCap r).le
    _ = _ * d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hK

end JSP960.BookJointSurvival
