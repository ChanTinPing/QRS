module

public import BookJointSurvivalReducedFamily
@[expose] public section

/-! Static replay slots identify the physical cutoff as either the final
time or one selected core coordinate. Their address space consists only
of offers not in that core, exactly as required by the clock split. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open PhysicalInvocation FirstRead MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

structure StaticAssaySlot {N : ℕ} (lengths : Fin N → ℕ) (g : Graph) where
  focus : Finset (HostEdge g)
  endOrCut : Option (Σ j, Fin (lengths j))

def StaticAssaySlot.cut {N : ℕ} {lengths : Fin N → ℕ} {g : Graph}
    (s : StaticAssaySlot lengths g) (t : ℝ) (u : CoreTimeArray lengths) : ℝ :=
  s.endOrCut.elim t (fun a => u a.1 a.2)

theorem StaticAssaySlot.measurable_cut {N : ℕ} {lengths : Fin N → ℕ} {g : Graph}
    (s : StaticAssaySlot lengths g) (t : ℝ) : Measurable (s.cut t) := by
  unfold StaticAssaySlot.cut
  cases s.endOrCut with
  | none => exact measurable_const
  | some a => exact (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)

noncomputable def StaticAssaySlot.replayRoot {N : ℕ} {lengths : Fin N → ℕ} {g : Graph}
    (s : StaticAssaySlot lengths g) (os : List Offer) (ban : Finset Offer) (B : ℕ) :
    Call Unit g (trimOffers os ban) B :=
  rootCall () s.focus

noncomputable def replayClockKind {N : ℕ} {lengths : Fin N → ℕ} {g : Graph}
    {os : List Offer} {B : ℕ} {ban : Finset Offer}
    (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (hBan : ∀ T : OfferType os, T.val ∈ ban ↔ T ∈ Set.range key)
    (o : Address Unit g (trimOffers os ban) B) : freeIndices key := by
  refine ⟨thinType ban o.2,?_⟩
  intro h
  have hn : o.2.val ∉ ban :=
    ((mem_trim_iff os ban _).mp (List.mem_toFinset.mp o.2.property)).2
  exact hn ((hBan _).mpr h)

theorem replayClockKind_value {N : ℕ} {lengths : Fin N → ℕ} {g : Graph}
    {os : List Offer} {B : ℕ} {ban : Finset Offer}
    (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (hBan : ∀ T : OfferType os, T.val ∈ ban ↔ T ∈ Set.range key)
    (o : Address Unit g (trimOffers os ban) B) :
    (replayClockKind key hBan o).val.val = o.2.val := rfl

theorem certificate_projection_back {X J K V : Type*} {A : J → Type*}
    (run : (j : J) → X → List (A j) × Bool)
    (kind : (Σ j, A j) → K) (proj : K → V) (x : X)
    (h : certifiedFiber run (proj ∘ kind) x) : certifiedFiber run kind x := by
  refine ⟨h.1,?_,?_⟩
  · intro j
    have ht := h.2.1 j
    rw [Function.comp_def] at ht
    change ((run j x).1.map (proj ∘ fun a => kind ⟨j,a⟩)).Nodup at ht
    rw [← List.map_map] at ht
    exact ht.of_map _
  · intro j k hj
    apply List.disjoint_left.mpr
    intro v hvj hvk
    have ha : proj v ∈ ((run j x).1.map (fun a => (proj ∘ kind) ⟨j,a⟩)) := by
      obtain ⟨a,hm,he⟩ := List.mem_map.mp hvj
      exact List.mem_map.mpr ⟨a,hm,congrArg proj he⟩
    have hb : proj v ∈ ((run k x).1.map (fun a => (proj ∘ kind) ⟨k,a⟩)) := by
      obtain ⟨a,hm,he⟩ := List.mem_map.mp hvk
      exact List.mem_map.mpr ⟨a,hm,congrArg proj he⟩
    exact List.disjoint_left.mp (h.2.2 j k hj) ha hb

set_option maxHeartbeats 900000 in
/-- Apply the physical per-shape theorem to scanners on the genuine
reduced catalogue, using only data fixed by the static plan. -/
theorem static_plan_mass_upper
    {J : Type*} [Fintype J] {N : ℕ} (lengths : Fin N → ℕ) {g : Graph} {os : List Offer}
    (ban : Finset Offer) (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (hBan : ∀ T : OfferType os, T.val ∈ ban ↔ T ∈ Set.range key)
    (B D : ℕ) (t : ℝ) (slot : J → StaticAssaySlot lengths g)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (cert : Set (OfferType os → ℝ))
    (hActual : ∀ x ∈ cert,
      let u := packCore lengths (fun a => x (key a))
      (∀ j, StrictMono (u j)) ∧
      certifiedFiber (Addr := fun _ : J => Address Unit g (trimOffers os ban) B)
        (fun j (_ : Unit) => (Eager.scanner (catalog ∘ nextCall) D ((slot j).cut t u)
          (catalog ((slot j).replayRoot os ban B))).run (fun a => x (thinType ban a.2)))
        (fun p => p.2.2.val) ())
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ v, w v ∂μ) ≠ 0) (hFin : (∫⁻ v, w v ∂μ) < ⊤)
    (hPriv : ∀ u, (∀ j, StrictMono (u j)) →
      (∏ j, PriorityClockLaw.clockMeasure μ {x : Address Unit g (trimOffers os ban) B → ℝ |
        ((Eager.scanner (catalog ∘ nextCall) D ((slot j).cut t u)
          (catalog ((slot j).replayRoot os ban B))).run x).2 = true})
        ≤ β * ∏ j, ∏ i, w (u j i)) :
    PriorityClockLaw.clockMeasure μ cert ≤
      β * ∏ j, (∫⁻ v, w v ∂μ)^(lengths j) * ((lengths j).factorial : ℝ≥0∞)⁻¹ := by
  classical
  apply physical_fixed_certificate_upper lengths key μ
    (fun _ => catalog ∘ nextCall) (fun j => catalog ((slot j).replayRoot os ban B))
    (fun _ => D) (fun j => (slot j).cut t) (fun j => (slot j).measurable_cut t)
    (fun p => replayClockKind key hBan p.2) cert _ β w hw hPos hFin hPriv
  intro x hx
  have hA := hActual x hx
  refine ⟨hA.1,?_⟩
  exact certificate_projection_back _ _ (fun i : freeIndices key => i.val.val) _ hA.2

end JSP960.BookJointSurvival.Timeline
