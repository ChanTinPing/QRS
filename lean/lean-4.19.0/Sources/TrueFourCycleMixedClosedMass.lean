module

public import TrueFourCycleMixedLocalProduct
@[expose] public section

/-! The necessary mixed certificate has genuine calibrated mass on
the actual trimmed optical catalogue. Its bound retains the paid
factorial and allows polynomial loss only in the bounded mark count. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def mixedPairCertificate {g : Graph} {os : List Offer} {J W : ℕ}
    (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge) (B D : ℕ)
    (job : Offer → Fin J) (replica : Fin J → Offer → Fin W)
    (x : OfferType os × Fin W → ℝ) : Prop :=
  G.shapeClockOrder M (mixedLexClock (fun T => (job T).val)
    (rawReplicaPriority os x (fun T => replica (job T) T))) ∧
  certifiedFiber (Addr := fun _ : selectedPairedShapeRequests G seed M =>
    Address Unit g (trimOffers os G.shapeBan) B)
    (fun q (_ : Unit) =>
      let tape := rawReplicaPriority os x (replica (job (selectedPairOffer q)))
      (shapeReplayScanner G B D (shapeRequestTime tape 1 q.val) q.val).run
        (fun o => tape o.2.val))
    (fun p => p.2.2.val) ()

theorem mixedPairCertificate_agrees_on_ban
    {g : Graph} {os : List Offer} {J W : ℕ}
    (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge) (B D : ℕ)
    {job job' : Offer → Fin J} (replica : Fin J → Offer → Fin W)
    (hSame : ∀ T ∈ G.shapeBan, job T = job' T)
    (x : OfferType os × Fin W → ℝ) :
    mixedPairCertificate (g := g) G seed M B D job replica x ↔
      mixedPairCertificate (g := g) G seed M B D job' replica x := by
  have hQ (q : selectedPairedShapeRequests G seed M) :
      job (selectedPairOffer q) = job' (selectedPairOffer q) :=
    hSame _ (selectedPairOffer_mem_ban q)
  have hLex (p : ℕ × Edge) (hp : p ∈ G.visibleBirthList) :
      mixedLexClock (fun T => (job T).val) (rawReplicaPriority os x (fun T => replica (job T) T))
        (shapeBirthOffer p) =
      mixedLexClock (fun T => (job' T).val) (rawReplicaPriority os x (fun T => replica (job' T) T))
        (shapeBirthOffer p) := by
    have hh := hSame (shapeBirthOffer p) (Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,rfl⟩)
    simp only [mixedLexClock,rawReplicaPriority,hh]
  have hOrder : G.shapeClockOrder M (mixedLexClock (fun T => (job T).val)
      (rawReplicaPriority os x (fun T => replica (job T) T))) ↔
      G.shapeClockOrder M (mixedLexClock (fun T => (job' T).val)
      (rawReplicaPriority os x (fun T => replica (job' T) T))) := by
    constructor
    · intro h A ha C hc u v hR
      rw [← hLex A ha,← hLex C hc]
      exact h A ha C hc u v hR
    · intro h A ha C hc u v hR
      rw [hLex A ha,hLex C hc]
      exact h A ha C hc u v hR
  unfold mixedPairCertificate
  rw [hOrder]
  simp only [hQ]

set_option maxHeartbeats 2400000 in
theorem mixed_pair_certificate_mass_calibrated
    {m J W : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hF : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (hHost : L.host = g.toFinset) (hTyHost : ∀ i, ty i ∈ os)
    (B D : ℕ) (job : Offer → Fin J) (replica : Fin J → Offer → Fin W)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*M.card)) :
    let b := (L.retainedBirths M).card
    let rate := ((2*M.card*J : ℕ) : ℝ)*((1+eta)^2*timeBudget d)
    (PriorityClockLaw.clockMeasure clockMeasure
      {x : OfferType os × Fin W → ℝ |
        mixedPairCertificate (g := g) (F.mapNodes L.visibleShapeNode) L.seed M B D job replica x}).toReal ≤
      (1+2*d)^(4*M.card)*rate^b/(b.factorial : ℝ) := by
  classical
  let G := F.mapNodes L.visibleShapeNode
  let b := (L.retainedBirths M).card
  let Bc := 2*M.card*J
  let A := (1+eta)^2*timeBudget d
  let w := fun t => (1+eta)^2*weight d t
  let floor := weight d 1
  let β : ℝ := (1+2*d)^(4*M.card)
  let Q : Set (OfferType os × Fin W → ℝ) :=
    {x | mixedPairCertificate (g := g) G L.seed M B D job replica x}
  let Qw := Q ∩ {x | ∀ z, x z ∈ Icc (0:ℝ) 1}
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hAE : Q =ᵐ[PriorityClockLaw.clockMeasure clockMeasure] Qw := by
    filter_upwards [iid_clock_coordinates_unit (I := OfferType os × Fin W)] with x hx
    exact ⟨fun h => ⟨h,fun i => ⟨(hx i).1.le,(hx i).2⟩⟩,And.left⟩
  change (PriorityClockLaw.clockMeasure clockMeasure Q).toReal ≤ β*((Bc:ℝ)*A)^b/(b.factorial:ℝ)
  rw [measure_congr hAE]
  obtain ⟨N,hNC,hN⟩ := decoded_mixed_numeric_numbering L M F hF hOrient ty hTy os hTyHost job replica
  have hChain : N.nChain ≤ Bc := by
    rw [hNC]
    apply Nat.mul_le_mul_right
    rw [Fintype.card_coe]
    exact (L.asResourceForest.chain_count_le_cutpoints M).trans (L.asResourceForest.cutpoints_card_le M)
  have hB : G.shapeBan = L.retainedBirthTypes M ty := L.shapeBan_eq M F hF hOrient ty hTy
  have hRow (e : Edge) (_ : e ∈ g.toFinset) : (incidence G.shapeBan e).card ≤ 2+2*M.card := by
    rw [hB]
    exact L.banned_incidence_for_marks M ty hTy e
  have hLoc := hLocal G.shapeBan hRow
  have hPrivate := (L.local_shape_inputs_from_canonical_call M F hF hOrient ty hTy hHost B D 1
    (Icc (0:ℝ) 1) ((1+eta)*benchmark d 1) w hLoc.1 hLoc.2).2
  have hf : 0 < floor := weight_pos hd.le (by norm_num)
  have hf1 : floor ≤ 1 := by
    unfold floor weight
    apply inv_le_one_of_one_le₀
    nlinarith
  have hW (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : floor ≤ w t := by
    have hb : floor ≤ weight d t := by simpa [floor,weight,scale] using weight_lower hd.le ht
    have hb' : 0 < weight d t := weight_pos hd.le ht.1
    have hOne : 1 ≤ (1+eta)^2 := by nlinarith
    exact hb.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hb'.le)
  have hI : (∫⁻ t, ENNReal.ofReal (w t) ∂clockMeasure) = ENNReal.ofReal A := scaled_clock_measure hd
  have hA : 0 < A := by
    unfold A timeBudget
    apply mul_pos
    · positivity
    · exact div_pos (Real.log_pos (by linarith)) (by positivity)
  have hβ : 0 ≤ β := by unfold β; positivity
  have hInv : floor⁻¹ = 1+2*d := by simp [floor,weight]
  let pick (q : selectedPairedShapeRequests G L.seed M) := replica (job (selectedPairOffer q))
  have hSlot (q : selectedPairedShapeRequests G L.seed M) :
      ∃ p : (ℕ × Edge) × (ℕ × Edge), q.val = .inr p ∧
        (N.key (mixedPaidSlot N q)).1.val = shapeBirthOffer p.2 ∧
        (N.key (mixedPaidSlot N q)).2 = pick q (shapeBirthOffer p.2) := by
    obtain ⟨s,t,hq⟩ := q.property.2
    have hs : selectedPairOffer q = shapeBirthOffer t := by unfold selectedPairOffer; rw [hq]
    have hh := mixedPaidSlot_physical N q
    have ht := N.tag (mixedPaidSlot N q)
    rw [hh,hs] at ht
    exact ⟨(s,t),hq,hh.trans hs,by simpa only [pick,hs] using ht⟩
  have hMass := mixed_paired_fixed_physical_mass (g := g) G L.seed M B D N.length N.key
    N.inBan pick (mixedPaidSlot N) hSlot clockMeasure (Icc (0:ℝ) 1) measurableSet_Icc Qw
    (fun x hx => ⟨N.increasing x hx.1.1,fun _ _ => hx.2 _,hx.1.2⟩)
    (ENNReal.ofReal β) (fun t => ENNReal.ofReal (w t))
    (by unfold w weight; fun_prop)
    (by rw [hI]; exact (ENNReal.ofReal_pos.mpr hA).ne')
    (by rw [hI]; exact ENNReal.ofReal_lt_top)
    (fun u _ hu => by
      have hh := mixed_pair_product_on_window L M F hF hOrient ty hTy B D N hN
        (Icc (0:ℝ) 1) w hf hf1 hW hPrivate u hu
      rwa [hInv] at hh)
  rw [hI] at hMass
  have hVol := ennreal_chain_volumes_le N.length (ENNReal.ofReal A) ENNReal.ofReal_ne_top
    b Bc hN (by simpa using hChain)
  simp only [ENNReal.toReal_ofReal hA.le] at hVol
  have hAll := hMass.trans (mul_le_mul_right hVol _)
  have hNR : 0 ≤ ((Bc:ℝ)*A)^b/(b.factorial:ℝ) := by positivity
  rw [← ENNReal.ofReal_mul hβ] at hAll
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAll
  rw [ENNReal.toReal_ofReal (mul_nonneg hβ hNR)] at hReal
  simpa only [mul_div_assoc] using hReal

end
end JSP960.TrueFourCycle

