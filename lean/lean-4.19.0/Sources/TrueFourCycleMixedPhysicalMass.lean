module

public import TrueFourCycleMixedPairReplay
public import TrueFourCyclePaidChainMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

/-! Fixed-code mass of mixed actual pair replays on finite raw replica
arrays. After pinning the actual birth keys the complement remains iid.
Physical type disjointness guarantees raw-key disjointness even though
different replays can select different hybrids. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

noncomputable instance selectedPairedShapeRequestsFintype (G : LabelledPlane PhysicalShapeNode)
    (seed M : Finset Edge) : Fintype (selectedPairedShapeRequests G seed M) := by
  classical
  exact Fintype.ofInjective (fun q : selectedPairedShapeRequests G seed M =>
    (⟨q.val,q.property.1⟩ : {a // a ∈ G.shapeRequests seed M}))
    (fun _ _ h => Subtype.ext (congrArg (fun a : {q // q ∈ G.shapeRequests seed M} => a.val) h))

theorem certifiedFiber_refine_key {X J K K' : Type*} {Addr : J → Type*}
    (run : (j : J) → X → List (Addr j) × Bool)
    (old : (Σ j, Addr j) → K) (new : (Σ j, Addr j) → K') (proj : K' → K)
    (h : ∀ a, proj (new a) = old a) (x : X) (hx : certifiedFiber run old x) :
    certifiedFiber run new x := by
  refine ⟨hx.1,?_,?_⟩
  · intro j
    have he : (((run j x).1.map (fun a => new ⟨j,a⟩)).map proj) =
        (run j x).1.map (fun a => old ⟨j,a⟩) := by
      simp only [List.map_map,Function.comp_def,h]
    exact (he.symm ▸ hx.2.1 j).of_map _
  · intro j k hne
    apply List.disjoint_left.mpr
    intro key hj hk
    obtain ⟨a,ha,hA⟩ := List.mem_map.mp hj
    obtain ⟨b,hb,hB⟩ := List.mem_map.mp hk
    have he : old ⟨j,a⟩ = old ⟨k,b⟩ := by
      rw [← h ⟨j,a⟩,← h ⟨k,b⟩,hA,hB]
    exact List.disjoint_left.mp (hx.2.2 j k hne)
      (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨b,hb,he.symm⟩)

def rawReplicaPriority (os : List Offer) {W : ℕ}
    (x : OfferType os × Fin W → ℝ) (pick : Offer → Fin W) (T : Offer) : ℝ :=
  if h : T ∈ os.toFinset then x (⟨T,h⟩,pick T) else 0

@[simp] theorem rawReplicaPriority_on_type (os : List Offer) {W : ℕ}
    (x : OfferType os × Fin W → ℝ) (pick : Offer → Fin W) (T : OfferType os) :
    rawReplicaPriority os x pick T.val = x (T,pick T.val) := by
  simp [rawReplicaPriority,T.property]

def mixedFreeKey {os : List Offer} {W : ℕ} {A : Type*}
    (key : A ↪ OfferType os × Fin W)
    (ban : Finset Offer) (hBan : ∀ a, (key a).1.val ∈ ban)
    (pick : Offer → Fin W) (T : OfferType (trimOffers os ban)) : freeIndices key :=
  ⟨(thinType ban T,pick T.val),by
    intro he
    obtain ⟨a,ha⟩ := he
    have hm : (key a).1.val = T.val := congrArg (fun z : OfferType os × Fin W => z.1.val) ha
    exact ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp T.property)).2 (hm ▸ hBan a)⟩

set_option maxHeartbeats 1900000 in
theorem mixed_paired_fixed_physical_mass
    {g : Graph} {os : List Offer} {W N : ℕ}
    (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge) (B D : ℕ)
    (lengths : Fin N → ℕ)
    (key : (Σ j, Fin (lengths j)) ↪ OfferType os × Fin W)
    (hBan : ∀ a, (key a).1.val ∈ G.shapeBan)
    (pick : selectedPairedShapeRequests G seed M → Offer → Fin W)
    (slot : selectedPairedShapeRequests G seed M → (Σ j, Fin (lengths j)))
    (hSlot : ∀ q, ∃ p : (ℕ × Edge) × (ℕ × Edge), q.val = .inr p ∧
      (key (slot q)).1.val = shapeBirthOffer p.2 ∧
      (key (slot q)).2 = pick q (shapeBirthOffer p.2))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (window : Set ℝ) (hWindow : MeasurableSet window)
    (F : Set (OfferType os × Fin W → ℝ))
    (hCert : ∀ x ∈ F,
      (∀ j, StrictMono (fun i : Fin (lengths j) => x (key ⟨j,i⟩))) ∧
      (∀ j i, x (key ⟨j,i⟩) ∈ window) ∧
      certifiedFiber
        (fun q (_ : Unit) =>
          (shapeReplayScanner (g := g) (os := os) G B D (shapeRequestTime (rawReplicaPriority os x (pick q)) 1 q.val)
            q.val).run (fun a => rawReplicaPriority os x (pick q) a.2.val))
        (fun z => z.2.2.val) ())
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ t, w t ∂μ) ≠ 0) (hFin : (∫⁻ t, w t ∂μ) < ⊤)
    (hPriv : ∀ u : CoreTimeArray lengths, (∀ j, StrictMono (u j)) →
      (∀ j i, u j i ∈ window) →
      (∏ q, replayPrivateMass (g := g) (os := os) G B D q.val (u (slot q).1 (slot q).2) μ)
        ≤ β * ∏ j, ∏ i, w (u j i)) :
    PriorityClockLaw.clockMeasure μ F ≤
      β * ∏ j, (∫⁻ t, w t ∂μ)^(lengths j) * ((lengths j).factorial : ℝ≥0∞)⁻¹ := by
  classical
  let J := selectedPairedShapeRequests G seed M
  let R := Address Unit g (trimOffers os G.shapeBan) B
  let cut (q : J) (u : CoreTimeArray lengths) := u (slot q).1 (slot q).2
  let keys : (Σ _ : J, R) → freeIndices key :=
    fun z => mixedFreeKey key G.shapeBan hBan (pick z.1) z.2.2
  have hMeas (q : J) : Measurable (cut q) :=
    (measurable_pi_apply (slot q).2).comp (measurable_pi_apply (slot q).1)
  refine physical_fixed_certificate_upper_on lengths key μ
    (J := J) (Addr := fun _ => R) (fun _ => catalog ∘ nextCall)
    (fun q => catalog (rootCall () (requestHostFocus g q.val))) (fun _ => D) cut hMeas keys
    window hWindow F ?_ β w hw hPos hFin ?_
  · intro x hx
    obtain ⟨hOrd,hWin,hR⟩ := hCert x hx
    let y := physicalReplay lengths key x
    refine ⟨hOrd,hWin,?_⟩
    have hCut (q : J) : cut q y.1 =
        shapeRequestTime (rawReplicaPriority os x (pick q)) 1 q.val := by
      obtain ⟨p,hp,hT,hMark⟩ := hSlot q
      rw [hp]
      change x (key (slot q)) = rawReplicaPriority os x (pick q) (shapeBirthOffer p.2)
      rw [← hT] at hMark ⊢
      rw [rawReplicaPriority_on_type,← hMark]
    let proj (v : freeIndices key) : Offer := v.val.1.val
    have hProj : ∀ (z : Σ _ : J, R), proj (keys z) = z.2.2.val := fun _ => rfl
    have hr (q : J) (a : R) :
        y.2 (keys ⟨q,a⟩) = rawReplicaPriority os x (pick q) a.2.val := by
      exact (rawReplicaPriority_on_type os x (pick q) (thinType G.shapeBan a.2)).symm
    let S (q : J) (_ : Unit) :=
      (shapeReplayScanner (g := g) (os := os) G B D
        (shapeRequestTime (rawReplicaPriority os x (pick q)) 1 q.val) q.val).run
        (fun a => rawReplicaPriority os x (pick q) a.2.val)
    have hK := certifiedFiber_refine_key S (fun z => z.2.2.val) keys proj hProj () hR
    change certifiedFiber (fun q z =>
      (shapeReplayScanner (g := g) (os := os) G B D (cut q z.1) q.val).run (fun a => z.2 (keys ⟨q,a⟩))) keys y
    unfold certifiedFiber at hK ⊢
    simpa only [hCut,hr,S] using hK
  · exact hPriv

end
end JSP960.TrueFourCycle

