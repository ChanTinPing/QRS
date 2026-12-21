module

public import BookPrivateCavityBannedAsymptotic
public import BookPrivateCavityDisjointPairCalibration
public import BookPrivateCavityPhysicalBookAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.PreparedCalibration
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem no_common_offer_of_removed_parent (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) {e f : CutEdge g} (hne : e ≠ f)
    (parent : Offer) (hp : parent ∉ os)
    (he : e.1 ∈ faceEdges parent) (hf : f.1 ∈ faceEdges parent) :
    Disjoint ((physicalCatalog g os hw).offers e) ((physicalCatalog g os hw).offers f) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  apply hp
  have h := offer_eq_of_two_edges (fun h => hne (Subtype.ext h))
    ((mem_physicalCatalog g os hw a e).mp ha) ((mem_physicalCatalog g os hw a f).mp hb) he hf
  exact h ▸ a.2

theorem eventually_banned_pair_from_base_semigroup {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (g : Graph) (full : Finset Offer) (sub : List Offer)
        (_hwF : ∀ a ∈ full, Eligible g a) (_hwS : ∀ a ∈ sub.toFinset, Eligible g a),
      sub.toFinset ⊆ full →
      ∀ D δ J P : ℝ,
      x^a ≤ D → D ≤ x → 0 ≤ δ → δ ≤ x^(-a) → 0 ≤ J → J ≤ x^(a/4) →
      0 ≤ P → P ≤ x^(a/16) →
      (∀ t ∈ Icc 0 (normalizedFinalTime D),
        ‖NormedSpace.exp ((-t) • physicalTransition g full _hwF D)‖ ≤ P) →
      (∀ e : CutEdge g, ((incidence (full \ sub.toFinset) e.1).card:ℝ) ≤ J) →
      (∀ e : CutEdge g, |((incidence full e.1).card:ℝ)-D| ≤ δ*D) →
      ∀ (Root : Type*) [Fintype Root] (L n : ℕ),
      8*Real.exp 1*D ≤ n →
      ∀ (c : Call Root g sub L) (e f : CutEdge g),
      e ≠ f → c.focus = {e,f} → c.parent = none →
      (n = 0 ∨ c.history.back.length+(n-1) ≤ L) →
      ∀ parent : Offer, parent ∉ sub.toFinset →
      e.1 ∈ faceEdges parent → f.1 ∈ faceEdges parent →
      ∀ t ∈ Icc 0 1,
        (1-3*x^(-a/4))^2*weight D t ≤ (callMass c n t).toReal ∧
        (callMass c n t).toReal ≤ (1+3*x^(-a/4))^2*weight D t := by
  have hCut := eventually_linear_cutoff_error ha ha1
  have hSt := eventually_banned_scalar_stability ha
  have hLog := Asymptotics.IsLittleO.bound (isLittleO_log_rpow_atTop (show 0 < a/16 by linarith))
    (show (0:ℝ)<1 by norm_num)
  have hDsmall := (tendsto_rpow_atTop ha).eventually_ge_atTop 4
  filter_upwards [hCut,hSt,hLog,hDsmall,eventually_ge_atTop (3:ℝ)] with
    x hCutx hStx hLogx hDx hx g full sub hwF hwS hSub D δ J P hDlo hDhi hδ0 hδ hJ0 hJ
    hP0 hP hOrig hPer hLive Root iF L n hDepth c e f hne hFoc hPar hCap parent hPban he hf t ht
  let S := normalizedFinalTime D
  let r := x^(-a/4)
  let Q := P*Real.exp (P*S*(2*J/D))
  let ε := 3*r
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hD4 : 4 ≤ D := hDx.trans hDlo
  have hD0 : 0 < D := by linarith
  have hS0 : 0 ≤ S := (normalizedFinalTime_pos hD0).le
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul] at hLogx
  have hS := (normalizedFinalTime_le_log hx hD0 hDhi).trans hLogx
  obtain ⟨hd0,hdHalf,hQ0,_,hBudget⟩ := hStx D S P δ J hDlo hS0 hS hP0 hP hδ0 hδ hJ0 hJ
  have hSem := physical_banned_semigroup_bound g full hwF sub.toFinset hSub hwS hD0 hJ0 hP0 hPer hOrig
  obtain ⟨hC,hFr,hMin⟩ := physical_banned_counts g full sub.toFinset hSub hwS hD0 hD4 hdHalf hPer hLive
  have hSep := no_common_offer_of_removed_parent g sub.toFinset hwS hne parent hPban he hf
  obtain ⟨hr0,hr4,hErr⟩ := hCutx D n hDlo hDhi hDepth
  have hErr' : ((2:ℝ)*D)*(1/2:ℝ)^n ≤ (ε-2*r)*benchmark D 1 := by
    change 2*D*(1/2:ℝ)^n ≤ (3*r-2*r)*benchmark D 1
    change 2*r*benchmark D 1+2*D*(1/2:ℝ)^n ≤ (3*r)*benchmark D 1 at hErr
    linarith only [hErr]
  have hε1 : ε ≤ 1 := by change r ≤ 1/4 at hr4; change 3*r ≤ 1; linarith
  have hε : 2*r ≤ ε := by change 0 < r at hr0; change 2*r ≤ 3*r; linarith
  have hb := disjoint_physical_pair_uniform hwS c e f hne hFoc hPar hSep n hCap hD0 hr0 hr4 hd0
    (show (0:ℝ) ≤ 2 by norm_num) hQ0 hε hε1 hSem hC hFr hMin hBudget (by linarith) hErr' ht
  exact hb

/-- Polynomially small upper budget for the true pre-ban semigroup,
derived from actual wheel and codegree data rather than postulated. -/
theorem eventually_wheels_to_base_semigroup
    (j k : ℕ) {a s : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hj : 3 ≤ 2^(j+1)) (hsize : 1 ≤ s*((2^j-1:ℕ):ℝ))
    (hk : 8 ≤ (a/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a),
      ∀ (D δ η : ℝ),
      (N:ℝ)^s ≤ D → D ≤ (N:ℝ) → 0 ≤ δ → δ ≤ (N:ℝ)^(-a) → η ≤ (N:ℝ)^(-a) →
      (∀ a, Eligible g a → a ∈ os) →
      (∀ e ∈ g.toFinset, e.1 < e.2) → (∀ e ∈ g.toFinset, e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os e).card:ℝ)-D| ≤ δ*D) →
      (∀ u : GraphVertex g, ∀ b : ℕ, b+3 < 2^(j+1) →
        ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1)) wheelRequired g).card:ℝ) ≤
          2*D^(b+3)) →
      (∀ u : GraphVertex g,
        ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) u.1))
          wheelRequired g).card:ℝ) ≤ (1+η)*D^(2^(j+1))) →
      ∀ (_w : CutEdge g), ∀ t ∈ Icc 0 (normalizedFinalTime D),
        ‖NormedSpace.exp ((-t) • physicalTransition g os hw D)‖ ≤ (N:ℝ)^(a/16) := by
  classical
  let γ := a/(2*((2^(j+1):ℕ):ℝ))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγa : γ ≤ a := by
    have hh : (1:ℝ) ≤ ((2^(j+1):ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2^(j+1) by omega)
    unfold γ
    apply (div_le_iff₀ (show 0 < 2*((2^(j+1):ℕ):ℝ) by positivity)).mpr
    nlinarith [mul_nonneg ha.le (show 0 ≤ 2*((2^(j+1):ℕ):ℝ)-1 by linarith)]
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htrace := hNcast.eventually (eventually_wheel_trace_budget j (show (0:ℝ) ≤ 2 by norm_num) ha has hsize)
  have hGamma : 0 < γ/2 := by linarith
  have hBase := hNcast.eventually (eventually_semigroup_budget k hGamma (show 0 < a/16 by linarith)
    (show 4 ≤ γ/2*(k:ℝ) by change 8 ≤ γ*(k:ℝ) at hk; linarith only [hk]))
  have hGamma4 := hNcast.eventually ((tendsto_rpow_atTop hGamma).eventually_ge_atTop 4)
  have hD4 := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 4)
  have hδHalf := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 2)
  filter_upwards [hBase,hGamma4,htrace,hD4,hδHalf,eventually_ge_atTop (3:ℕ)] with
    N hBaseN hGammaN htraceN hD4N hδHalfN hN g os hw D δ η hD hDm hδ0 hδ hη
    hpool hsort hbounds hguard hwheel hmain w t ht
  have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hNp : (0:ℝ) < N := by linarith
  have hDa := (Real.rpow_le_rpow_of_exponent_le hN1 has).trans hD
  have hDmin : 4 ≤ D := hD4N.trans hDa
  have hDpos : 0 < D := by linarith
  have hδhalf : δ ≤ 1/2 := by
    refine hδ.trans ?_
    rw [Real.rpow_neg hNp.le,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hδHalfN
  obtain ⟨hc,hf,_⟩ := physical_counts_from_live_guard g os hw hDpos hδhalf hDmin hguard
  let Δ := ⌊2*D⌋₊
  have hΔ1 : 1 ≤ Δ := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have hΔ2 : (Δ:ℝ) ≤ 2*D := Nat.floor_le (by positivity)
  have hHi (e : Edge) (he : e ∈ g.toFinset) : (edgeHitChoices os e).card ≤ Δ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hh := (abs_le.mp (hguard e he)).2
    have h := mul_le_mul_of_nonneg_right hδhalf hDpos.le
    linarith
  let β := (N:ℝ)^(-γ)
  let r := (N:ℝ)^(-a/4)
  have hβ : 0 ≤ β := Real.rpow_nonneg hNp.le _
  have hNo (e : CutEdge g) := (hsort e.1 e.2).ne
  have hLoc (u : GraphVertex g) :
      ‖localLinkDiscrepancy (physicalTransition g os hw D)
        (graphLeft g) (graphRight g) u‖ ≤ δ+β := by
    apply physical_link_discrepancy_of_trace g os hw hDpos hδ0 hβ hNo hf u j
    rw [physicalLink_trace_walk]
    have hβ' : β = (N:ℝ)^(-a/(2*((2^(j+1):ℕ):ℝ))) := by unfold β γ; rw [neg_div]
    have hBudget := htraceN D η δ hD hη hδ0 hδ
    rw [← hβ'] at hBudget
    exact physical_dyadic_walk_bound_of_wheels N j hj g os hw hpool hsort hbounds u
      (by linarith) hΔ1 hΔ2 hHi (by norm_num) (hwheel u)
      ((div_le_iff₀ (pow_pos hDpos _)).mpr (hmain u)) hBudget
  have hGlobal := physical_local_link_to_resource g os hw D hNo (add_nonneg hδ0 hβ) hLoc
  let S := normalizedFinalTime D
  let A := (physicalCatalog g os hw).toPrivateIncidence (cutCatalog_incidence _ _ _)
  let : Nonempty (GraphVertex g) := ⟨graphLeft g w⟩
  have hEta : 2*(δ+β) ≤ (N:ℝ)^(-(γ/2)) := by
    have hδ' := hδ.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -a ≤ -γ))
    have hh := mul_le_mul_of_nonneg_right hGammaN (Real.rpow_nonneg hNp.le (-γ))
    change (4:ℝ)*(N:ℝ)^(-γ) ≤ (N:ℝ)^(γ/2)*(N:ℝ)^(-γ) at hh
    rw [← Real.rpow_add hNp,show γ/2 + -γ = -(γ/2) by ring] at hh
    have hβ' : β ≤ (N:ℝ)^(-γ) := le_rfl
    linarith only [hδ',hβ',hh]
  have hS := (normalizedFinalTime_pos hDpos).le
  have hCount (i : CutEdge g) : (((A.faces i).card:ℝ)/D ≤ 2) := by
    have hcard : (A.faces i).card = ((physicalCatalog g os hw).offers i).card :=
      toPrivateIncidence_card (physicalCatalog g os hw) (cutCatalog_incidence _ _ _) i
    rw [hcard]
    exact hc i
  have hSem := transition_spectral_semigroup A (graphLeft g) (graphRight g) (graphDegree_pos g)
    hS hDpos (show (0:ℝ) ≤ 2 by norm_num) (show 0 ≤ 2*(δ+β) by positivity) hCount hGlobal k t ht
  refine hSem.trans ?_
  have hDim := physical_resource_sqrt_le hsort hbounds
  exact hBaseN _ _ _ (Real.sqrt_nonneg _) hDim hS (normalizedFinalTime_le_log hN3 hDpos hDm)
    (by positivity) hEta

end JSP960.BookPrivateCavity

