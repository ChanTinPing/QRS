module

public import BookJointSurvivalRealRankUpper
public import BookPrivateCavityBannedSingletonIntegration
public import BookPrivateCavityBannedPairIntegration
@[expose] public section

/-! The real paid decoder receives its calibration from a full
pre-ban physical incidence semigroup by paying the actual disabled
wedges and exactly the retained per-row incidence budget. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookPrivateCavity MeasureTheory Set Filter
open scoped Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem trimmed_enabled_set (full : Finset Offer) (F : Finset Edge) (ban : Finset Offer) :
    (trimOffers (full.toList.filter (enabled F)) ban).toFinset = enabledList F full \ ban := by
  ext T
  simp [trimOffers,enabledList,and_comm,and_left_comm]

theorem trimmed_enabled_eligible {g : Graph} (full : Finset Offer) (F : Finset Edge)
    (hW : ∀ t ∈ full, Eligible g t) (ban : Finset Offer) :
    ∀ t ∈ (trimOffers (full.toList.filter (enabled F)) ban).toFinset, Eligible g t := by
  rw [trimmed_enabled_set]
  intro t h
  exact hW _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1

theorem seed_enabled_notrim (full : Finset Offer) (F : Finset Edge) :
    trimOffers (full.toList.filter (enabled F)) ∅ = full.toList.filter (enabled F) := by
  simp [trimOffers]

set_option maxHeartbeats 600000 in
theorem physical_calibration_from_base {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (g : Graph) (full : Finset Offer) (hw : ∀ t ∈ full, Eligible g t)
        (F : Finset Edge) (J D B : ℕ) (d δ P : ℝ),
      x^u ≤ d → d ≤ x → 0 ≤ δ → δ ≤ x^(-u) → 0 ≤ P → P ≤ x^(u/16) →
      ((F.card^2+J:ℕ):ℝ) ≤ x^(u/4) →
      8*Real.exp 1*d ≤ D → D ≤ B+1 →
      (∀ t ∈ Icc 0 (normalizedFinalTime d),
        ‖NormedSpace.exp ((-t) • physicalTransition g full hw d)‖ ≤ P) →
      (∀ e : CutEdge g, |((incidence full e.1).card:ℝ)-d| ≤ δ*d) →
      let os := full.toList.filter (enabled F)
      let eta := 3*x^(-u/4)
      BannedPrivateUpper g os B D d eta J ∧
      (∀ hF : F ⊆ g.toFinset, SeedPrivateUpper hF os B D d eta) := by
  classical
  have hQ := eventually_banned_pair_from_base_semigroup hu hu₁
  have hS := eventually_banned_singleton_from_base_semigroup hu hu₁
  filter_upwards [hQ,hS] with x hPair hSingle
  intro g full hw F J D B d δ P hlo hhi hδ₀ hδ hP₀ hP hJ hD hB hOp hCount
  let os := full.toList.filter (enabled F)
  let eta := 3*x^(-u/4)
  let budget : ℝ := ((F.card^2+J:ℕ):ℝ)
  have hBudget : 0 ≤ budget := by unfold budget; positivity
  have hfuel (Root : Type) (tag : Root) (as : List Offer) (S : Finset (HostEdge g)) :
      D = 0 ∨ (rootCall (os := as) (L := B) tag S).history.back.length+(D-1) ≤ B :=
    Or.inr (by simp [rootCall,History.empty]; omega)
  have hSub (ban : Finset Offer) : (trimOffers os ban).toFinset ⊆ full := by
    rw [trimmed_enabled_set]
    exact fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have hInc (ban : Finset Offer) (hban : ∀ e ∈ g.toFinset, (incidence ban e).card ≤ J) :
      ∀ e : CutEdge g, ((incidence (full \ (trimOffers os ban).toFinset) e.val).card:ℝ) ≤ budget := by
    intro e
    rw [trimmed_enabled_set]
    unfold budget
    exact_mod_cast (reduced_incidence_defect F full ban e.val).trans
      (Nat.add_le_add_left (hban e.val e.property) _)
  have hS' (ban : Finset Offer) (hban : ∀ e ∈ g.toFinset, (incidence ban e).card ≤ J)
      (Root : Type) [Fintype Root] (tag : Root) (e : CutEdge g) :
      (callMass (rootCall (os := trimOffers os ban) (L := B) tag {e}) D 1).toReal ≤
        (1+eta)*benchmark d 1 :=
    (hSingle g full (trimOffers os ban) hw (trimmed_enabled_eligible full F hw ban) (hSub ban)
      d δ budget P hlo hhi hδ₀ hδ hBudget hJ hP₀ hP hOp (hInc ban hban) hCount Root B D hD
      _ e rfl rfl (hfuel Root tag _ {e}) 1 (by norm_num)).2
  constructor
  · intro ban hban
    constructor
    · exact hS' ban hban Unit ()
    · intro e f hef parent hPar he hf t ht
      exact (hPair g full (trimOffers os ban) hw (trimmed_enabled_eligible full F hw ban) (hSub ban)
        d δ budget P hlo hhi hδ₀ hδ hBudget hJ hP₀ hP hOp (hInc ban hban) hCount Unit B D hD
        _ e f hef rfl rfl (hfuel Unit () _ {e,f}) parent hPar he hf t ht).2
  · intro hF tag
    have hb := hS' ∅ (by simp [incidence]) (SeedTag F) tag (seedEmbed hF tag)
    have h := seed_enabled_notrim full F
    change trimOffers os ∅ = os at h
    let q (as : List Offer) : ℝ :=
      (callMass (rootCall (os := as) (L := B) tag {seedEmbed hF tag}) D 1).toReal
    change q (trimOffers os ∅) ≤ (1+eta)*benchmark d 1 at hb
    change q os ≤ (1+eta)*benchmark d 1
    exact (congrArg q h).symm.trans_le hb

end JSP960.BookJointSurvival.Timeline

