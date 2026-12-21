module

public import BookPrivateCavityBannedPairIntegration
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathEnvelope
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem physical_singleton_uniform
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e : CutEdge g)
    (hFocus : c.focus = {e}) (hParent : c.parent = none)
    (n : ℕ) (hCap : n = 0 ∨ c.history.back.length + (n-1) ≤ L)
    {D r δ B P ε : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hε : 2*r ≤ ε)
    (hE : ∀ s ∈ Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-s) • physicalTransition g os.toFinset hw D)‖ ≤ P)
    (hCount : ∀ e, (((physicalCatalog g os.toFinset hw).offers e).card:ℝ)/D ≤ B)
    (hForce : ∀ e, |1-(((physicalCatalog g os.toFinset hw).offers e).card:ℝ)/D| ≤ δ)
    (hmin : ∀ e, 2 ≤ ((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : P*normalizedFinalTime D*
      (δ+B*(3*(8*normalizedFinalTime D/D)+400*r^2))+8*normalizedFinalTime D/D < r)
    (hDepth : 4*Real.exp 1*(B*D) ≤ n)
    (hErr : (B*D)*(1/2:ℝ)^n ≤ (ε-2*r)*benchmark D 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-ε) * benchmark D t ≤ (callMass c n t).toReal ∧
    (callMass c n t).toReal ≤ (1+ε) * benchmark D t := by
  let C := physicalCatalog g os.toFinset hw
  have hCard (i : CutEdge g) : ((C.offers i).card:ℝ) ≤ B*D :=
    (div_le_iff₀ hD).mp (hCount i)
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C (B := B*D)
    (mul_nonneg hB hD.le) hCard
  have hchild := cutCatalog_child_nonempty (os.toFinset.attach)
    (physicalFace g os.toFinset hw) (physicalFace_card g os.toFinset hw) hmin
  have hwin (s : ℝ) (hs : s ∈ Icc 0 (normalizedFinalTime D)) : ‖incZ C M D s‖ ≤ r := by
    have hh := true_cavity_logtime_stable C (cutCatalog_incidence _ _ _) hchild M hM hV
      hD hr0 hr hδ hB hP hE hCount hForce hSmall s hs
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans hSmall.le)
  have both (i : CutEdge g) := finite_root_survive_uniform C M hM hV hchild i n hD
    (by linarith) (mul_nonneg hB hD.le) hCard hwin hDepth hErr hε ht
  classical
  have hc : DisjointFocus hw c := by
    intro a b ha hb hab
    rw [hFocus] at ha hb
    exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have hpos : 0 ≤ C.survive (C.depthHit n) e t := by
    unfold Catalog.survive
    exact Finset.prod_nonneg fun b _ => sub_nonneg.mpr
      ((depthHit_bounds C n e b t ht).2.trans ht.2)
  unfold callMass
  rw [physical_eager_probability_of_disjoint hw n c hc hCap t ht,
    physicalTapePass,hFocus,hParent,Finset.prod_singleton,
    tape_survival_root C n e t ht,ENNReal.toReal_ofReal hpos]
  exact both e

theorem eventually_banned_singleton_from_base_semigroup {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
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
      ∀ (c : Call Root g sub L) (e : CutEdge g),
      c.focus = {e} → c.parent = none →
      (n = 0 ∨ c.history.back.length+(n-1) ≤ L) →
      ∀ t ∈ Icc 0 1,
        (1-3*x^(-a/4))*benchmark D t ≤ (callMass c n t).toReal ∧
        (callMass c n t).toReal ≤ (1+3*x^(-a/4))*benchmark D t := by
  have hCut := eventually_linear_cutoff_error ha ha1
  have hSt := eventually_banned_scalar_stability ha
  have hLog := Asymptotics.IsLittleO.bound (isLittleO_log_rpow_atTop (show 0 < a/16 by linarith))
    (show (0:ℝ)<1 by norm_num)
  have hDsmall := (tendsto_rpow_atTop ha).eventually_ge_atTop 4
  filter_upwards [hCut,hSt,hLog,hDsmall,eventually_ge_atTop (3:ℝ)] with
    x hCutx hStx hLogx hDx hx g full sub hwF hwS hSub D δ J P hDlo hDhi hδ0 hδ hJ0 hJ
    hP0 hP hOrig hPer hLive Root iF L n hDepth c e hFoc hPar hCap t ht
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
  obtain ⟨hr0,hr4,hErr⟩ := hCutx D n hDlo hDhi hDepth
  have hErr' : ((2:ℝ)*D)*(1/2:ℝ)^n ≤ (ε-2*r)*benchmark D 1 := by
    change 2*D*(1/2:ℝ)^n ≤ (3*r-2*r)*benchmark D 1
    change 2*r*benchmark D 1+2*D*(1/2:ℝ)^n ≤ (3*r)*benchmark D 1 at hErr
    linarith only [hErr]
  have hε : 2*r ≤ ε := by change 0 < r at hr0; change 2*r ≤ 3*r; linarith
  have hb := physical_singleton_uniform hwS c e hFoc hPar n hCap hD0 hr0 hr4 hd0
    (show (0:ℝ) ≤ 2 by norm_num) hQ0 hε hSem hC hFr hMin hBudget (by linarith) hErr' ht
  exact hb


end JSP960.BookPrivateCavity

