module

public import RemovalTerminalLawEarlyHazard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! One-step drift of the genuine ordinary suppressed triangle-removal scan. -/
namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Two distinct edges uniquely identify a triangle in the canonical roster. -/
theorem offer_eq_of_two_edges {u t : Offer} {e f : Edge} (hef : e ≠ f)
    (eu : e ∈ u.edges) (fu : f ∈ u.edges) (et : e ∈ t.edges) (ft : f ∈ t.edges) : u = t := by
  obtain ⟨a,b,c,hab,hbc⟩ := u
  obtain ⟨x,y,z,hxy,hyz⟩ := t
  simp only [Offer.edges, List.mem_cons, List.not_mem_nil, or_false] at eu fu et ft
  rcases eu with rfl | rfl | rfl <;> rcases fu with rfl | rfl | rfl <;>
    rcases et with h₁ | h₁ | h₁ <;> rcases ft with h₂ | h₂ | h₂ <;>
    simp only [Prod.mk.injEq] at h₁ h₂
  all_goals
    try exact (hef rfl).elim
  all_goals
    have hh : a = x ∧ b = y ∧ c = z := by omega
    obtain ⟨rfl,rfl,rfl⟩ := hh
    rfl

/-- A live triangle remains live after one deletion exactly when no edge
    of it belongs to the deleted triangle. -/
theorem eligible_after_remove_iff (g : Graph) (hg : g.Nodup) (u t : Offer) :
    Eligible (removeOffer g u) t ↔ Eligible g t ∧ ∀ e ∈ t.edges, e ∉ u.edges := by
  simp only [eligible_iff_edges]
  constructor
  · intro h
    exact ⟨fun e he => mem_of_mem_remove (h e he),
      fun e he hu => not_mem_remove_of_touched hg hu (h e he)⟩
  · rintro ⟨h₁,h₂⟩ e he
    exact remove_preserves_untouched (h₁ e he) (h₂ e he)

/-- Codegree expressed as a count of live roster triangles through a fixed
    edge. For a full simple triangle roster this counts common neighbors. -/
noncomputable def trackingWedges (T : Finset Offer) (g : Graph) (e : Edge) : Finset Offer := by
  classical
  exact T.filter fun t => Eligible g t ∧ e ∈ t.edges

/-- Eligible next proposals of the ordinary process. -/
noncomputable def ordinaryChoices (T : Finset Offer) (g : Graph) (F : Finset Edge) : Finset Offer :=
  T.filter fun t => Eligible g t ∧ touches F.toList t = false

/-- Number of ordinary live proposals through a specified arm edge. -/
noncomputable def ordinaryIncidence (A : Finset Offer) (e : Edge) : ℕ :=
  (A.filter fun u => e ∈ u.edges).card

theorem ordinary_choice_avoids {T : Finset Offer} {g : Graph} {F : Finset Edge}
    {u : Offer} (hu : u ∈ ordinaryChoices T g F) {e : Edge} (he : e ∈ F) : e ∉ u.edges := by
  intro h
  have hh := touches_iff.mpr ⟨e, h, Finset.mem_toList.mpr he⟩
  rw [(Finset.mem_filter.mp hu).2.2] at hh
  contradiction

/-- Which current wedges disappear at a given one-step removal. -/
noncomputable def killedWedges (T : Finset Offer) (g : Graph) (e : Edge) (u : Offer) :
    Finset Offer := by
  classical
  exact (trackingWedges T g e).filter fun t => ∃ f ∈ t.edges, f ∈ u.edges

theorem killedWedges_card (T : Finset Offer) (g : Graph) (hg : g.Nodup)
    (e : Edge) (u : Offer) :
    (killedWedges T g e u).card =
      (trackingWedges T g e).card - (trackingWedges T (removeOffer g u) e).card := by
  classical
  have hh : killedWedges T g e u =
      trackingWedges T g e \ trackingWedges T (removeOffer g u) e := by
    ext t
    simp only [killedWedges, trackingWedges, Finset.mem_filter, Finset.mem_sdiff,
      eligible_after_remove_iff g hg]
    constructor
    · rintro ⟨h, f, hf, hu⟩
      exact ⟨h, fun h' => h'.2.1.2 f hf hu⟩
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      by_contra! ha
      exact hn ⟨h.1, ⟨h.2.1, ha⟩, h.2.2⟩
  rw [hh, Finset.card_sdiff_of_subset]
  intro t ht
  simp only [trackingWedges, Finset.mem_filter, eligible_after_remove_iff g hg] at ht ⊢
  exact ⟨ht.1, ht.2.1.1, ht.2.2⟩

/-- If e is protected, an actual allowed removal can hit a rooted wedge only
    through one of its two arms, never both. This is the exact source of the
    additive arm-incidence drift, not an independence assumption. -/
theorem triangle_killers_partition (T : Finset Offer) (g : Graph) (F : Finset Edge)
    (e f h : Edge) (he : e ∈ F) (t : Offer)
    (ht : t.edges.toFinset = {e,f,h}) :
    (ordinaryChoices T g F).filter (fun u => ∃ v ∈ t.edges, v ∈ u.edges) =
      ((ordinaryChoices T g F).filter (fun u => f ∈ u.edges)) ∪
        ((ordinaryChoices T g F).filter (fun u => h ∈ u.edges)) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hu,v,hvt,hvu⟩
    have hv : v ∈ ({e,f,h} : Finset Edge) := ht ▸ List.mem_toFinset.mpr hvt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (ordinary_choice_avoids hu he hvu).elim
    · exact Or.inl ⟨hu,hvu⟩
    · exact Or.inr ⟨hu,hvu⟩
  · intro hu
    rcases hu with ⟨hu,hf⟩ | ⟨hu,hh⟩
    · exact ⟨hu,f,List.mem_toFinset.mp (ht.symm ▸ (by simp)),hf⟩
    · exact ⟨hu,h,List.mem_toFinset.mp (ht.symm ▸ (by simp)),hh⟩

theorem triangle_killers_card (T : Finset Offer) (g : Graph) (F : Finset Edge)
    (e f h : Edge) (he : e ∈ F) (t : Offer)
    (ht : t.edges.toFinset = {e,f,h}) (hfh : f ≠ h) :
    ((ordinaryChoices T g F).filter (fun u => ∃ v ∈ t.edges, v ∈ u.edges)).card =
      ordinaryIncidence (ordinaryChoices T g F) f + ordinaryIncidence (ordinaryChoices T g F) h := by
  rw [triangle_killers_partition T g F e f h he t ht, ordinaryIncidence, ordinaryIncidence]
  apply Finset.card_union_of_disjoint
  refine Finset.disjoint_left.mpr fun u hu hv => ?_
  obtain ⟨ha, hfu⟩ := Finset.mem_filter.mp hu
  have hk : h ∈ u.edges := (Finset.mem_filter.mp hv).2
  have hft : f ∈ t.edges := List.mem_toFinset.mp (ht.symm ▸ (by simp))
  have hht : h ∈ t.edges := List.mem_toFinset.mp (ht.symm ▸ (by simp))
  have hut := offer_eq_of_two_edges hfh hfu hk hft hht
  have het : e ∈ t.edges := List.mem_toFinset.mp (ht.symm ▸ (by simp))
  exact ordinary_choice_avoids ha he (hut.symm ▸ het)


def wedgeArm₁ (e : Edge) (t : Offer) : Edge :=
  if e = (t.a,t.b) then (t.b,t.c) else (t.a,t.b)

def wedgeArm₂ (e : Edge) (t : Offer) : Edge :=
  if e = (t.a,t.c) then (t.b,t.c) else (t.a,t.c)

theorem wedge_arms (t : Offer) (e : Edge) (he : e ∈ t.edges) :
    t.edges.toFinset = {e,wedgeArm₁ e t,wedgeArm₂ e t} ∧
      wedgeArm₁ e t ≠ wedgeArm₂ e t := by
  have hab := ne_of_lt t.ab
  have hac := ne_of_lt (t.ab.trans t.bc)
  have hbc := ne_of_lt t.bc
  simp only [Offer.edges, List.mem_cons,List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl
  all_goals
    constructor
    · ext v
      simp [Offer.edges, wedgeArm₁, wedgeArm₂, hbc, Ne.symm hab,
        Ne.symm hbc, or_comm, or_left_comm, or_assoc]
    · simp [wedgeArm₁, wedgeArm₂, hab, hbc, Ne.symm hab, Ne.symm hbc]

/-- Exact total one-step decrement over the actual uniform live proposal
    roster. On a nonempty ordinary roster, divide by its cardinality for the
    conditional drift of the (negative) codegree change. -/
theorem ordinary_total_wedge_loss (T : Finset Offer) (g : Graph) (F : Finset Edge)
    (e : Edge) (he : e ∈ F) :
    (∑ u ∈ ordinaryChoices T g F, (killedWedges T g e u).card) =
      ∑ t ∈ trackingWedges T g e,
        (ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) +
          ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t)) := by
  classical
  let A := ordinaryChoices T g F
  let B := trackingWedges T g e
  have h (u : Offer) : (killedWedges T g e u).card =
      ∑ t ∈ B, if ∃ v ∈ t.edges, v ∈ u.edges then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [killedWedges, B]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have ha := wedge_arms t e ((Finset.mem_filter.mp ht).2.2)
  exact triangle_killers_card T g F e _ _ he t ha.1 ha.2

/-- The exact drift predicted by tracking all live arm incidences between
    common lower and upper bounds. -/
theorem ordinary_total_wedge_loss_bounds (T : Finset Offer) (g : Graph)
    (F : Finset Edge) (e : Edge) (he : e ∈ F) (L U : ℕ)
    (ht : ∀ t ∈ trackingWedges T g e,
      (L ≤ ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) ∧
       L ≤ ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t)) ∧
      (ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) ≤ U ∧
       ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t) ≤ U)) :
    (trackingWedges T g e).card * (2 * L) ≤
      (∑ u ∈ ordinaryChoices T g F, (killedWedges T g e u).card) ∧
    (∑ u ∈ ordinaryChoices T g F, (killedWedges T g e u).card) ≤
      (trackingWedges T g e).card * (2 * U) := by
  rw [ordinary_total_wedge_loss T g F e he]
  constructor
  · have h := Finset.sum_le_sum (s := trackingWedges T g e)
        (f := fun _ => 2 * L) (g := fun t =>
          ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) +
          ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t))
        (fun t h => by obtain ⟨⟨_,_⟩, _⟩ := ht t h; omega)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  · have h := Finset.sum_le_sum (s := trackingWedges T g e)
        (f := fun t => ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) +
          ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t))
        (g := fun _ => 2 * U)
        (fun t h => by obtain ⟨_,⟨_,_⟩⟩ := ht t h; omega)
    simpa [Finset.sum_const, nsmul_eq_mul] using h


/-- An allowed deletion can destroy at most three wedges at one protected
    edge: every killed rooted wedge injects into one of the removed edges. -/
theorem killedWedges_card_le_three (T : Finset Offer) (g : Graph) (F : Finset Edge)
    (e : Edge) (he : e ∈ F) (u : Offer) (hu : u ∈ ordinaryChoices T g F) :
    (killedWedges T g e u).card ≤ 3 := by
  classical
  let B := killedWedges T g e u
  have hw (t : B) : ∃ f ∈ t.val.edges, f ∈ u.edges := (Finset.mem_filter.mp t.property).2
  let arm (t : Offer) : Edge := if ht : t ∈ B then (hw ⟨t,ht⟩).choose else e
  have ha (t : Offer) (ht : t ∈ B) : arm t ∈ t.edges ∧ arm t ∈ u.edges := by
    simp only [arm, dite_eq_left ht]
    exact (hw ⟨t,ht⟩).choose_spec
  have hcard : B.card ≤ (offerEdges u).card := by
    apply Finset.card_le_card_of_injOn arm
    · exact fun t ht => (mem_offerEdges u _).mpr (ha t ht).2
    · intro t ht v hv hav
      have het : e ∈ t.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2
      have hev : e ∈ v.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
      have hne : e ≠ arm t := fun h => ordinary_choice_avoids hu he (h ▸ (ha t ht).2)
      exact offer_eq_of_two_edges hne het (ha t ht).1 hev (hav.symm ▸ (ha v hv).1)
  exact hcard.trans_eq (card_offerEdges u)

/-- The exact conditional second moment of the negative codegree change
    is at most three times its first absolute moment after dividing by the
    live roster size. This bounds the predictable martingale bracket. -/
theorem ordinary_wedge_secondMoment_le (T : Finset Offer) (g : Graph) (F : Finset Edge)
    (e : Edge) (he : e ∈ F) :
    (∑ u ∈ ordinaryChoices T g F, (killedWedges T g e u).card ^ 2) ≤
       3 * ∑ u ∈ ordinaryChoices T g F, (killedWedges T g e u).card := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  simpa [pow_two] using Nat.mul_le_mul_right (killedWedges T g e u).card
    (killedWedges_card_le_three T g F e he u hu)

/-- Drift is evaluated under the uniform current ordinary roster. This
    real-valued kernel bound is suitable for martingale normalization. -/
theorem ordinary_wedge_drift_bounds_real (T : Finset Offer) (g : Graph)
    (F : Finset Edge) (e : Edge) (he : e ∈ F) (L U : ℕ)
    (ht : ∀ t ∈ trackingWedges T g e,
      (L ≤ ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) ∧
       L ≤ ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t)) ∧
      (ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) ≤ U ∧
       ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t) ≤ U)) :
    let Q := ((ordinaryChoices T g F).card : ℝ)
    let C := ((trackingWedges T g e).card : ℝ)
    let R := (∑ u ∈ ordinaryChoices T g F, ((killedWedges T g e u).card : ℝ)) / Q
    C * (2 * L) / Q ≤ R ∧ R ≤ C * (2 * U) / Q := by
  dsimp only
  obtain ⟨h1,h2⟩ := ordinary_total_wedge_loss_bounds T g F e he L U ht
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast h1
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast h2


section ClockTracking
open MeasureTheory Set

/-- On the true ordinary path, the hazard integrand is the sum of actual
    roster codegrees at the protected seed edges, up to the cutoff. -/
theorem liveSeedWedges_timeSlice (F : Finset Edge) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s z : ℝ) :
    liveSeedWedges F T g clock ordinary s z =
      if z ≤ s then ∑ e ∈ F, ((trackingWedges T (scan g (beforeClock clock ordinary z)).1 e).card : ℝ)
      else 0 := by
  classical
  unfold liveSeedWedges activeBit activeHazardSet
  by_cases hz : z ≤ s
  · simp only [hz, ite_true, true_and, indicator_apply, Set.mem_ofPred_eq]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, trackingWedges]
    congr 1
    apply congrArg Finset.card
    ext t
    simp [and_left_comm, and_comm, mem_offerEdges]
  · simp [hz]

theorem integrable_liveSeedWedges (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Finset Edge) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ) :
    Integrable (liveSeedWedges F T g clock ordinary s) μ :=
  integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun t _ => integrable_activeBit μ g clock ordinary s t

/-- A uniform codegree tracking error along the ordinary scan may be
    integrated on the physical clock scale. This is the exact deterministic
    payment required on a good history, not a claim that the good history
    itself has high probability. -/
theorem integrated_codegree_tracking (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Finset Edge) (T : Finset Offer)
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer) (s : ℝ)
    (p err : ℝ → ℝ) (hp : Integrable p μ) (hE : Integrable err μ)
    (htrack : ∀ z ≤ s, ∀ e ∈ F,
      |((trackingWedges T (scan g (beforeClock clock ordinary z)).1 e).card : ℝ) - p z| ≤ err z) :
    |(∫ z, liveSeedWedges F T g clock ordinary s z ∂μ) -
        (F.card : ℝ) * (∫ z in Iic s, p z ∂μ)| ≤
      (F.card : ℝ) * (∫ z in Iic s, err z ∂μ) := by
  classical
  let H := liveSeedWedges F T g clock ordinary s
  let P := (Iic s).indicator p
  let E := (Iic s).indicator err
  have hH : Integrable H μ := integrable_liveSeedWedges μ F T g clock ordinary s
  have hP : Integrable P μ := hp.indicator measurableSet_Iic
  have hEr : Integrable E μ := hE.indicator measurableSet_Iic
  have ht (z : ℝ) : (F.card : ℝ) * (P z - E z) ≤ H z ∧
      H z ≤ (F.card : ℝ) * (P z + E z) := by
    simp only [H, P, E, liveSeedWedges_timeSlice, Set.indicator_apply, Set.mem_Iic]
    by_cases hz : z ≤ s
    · simp only [hz, ite_true]
      constructor
      · calc
          _ = ∑ _ ∈ F, (p z - err z) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun e he => by
            have hh := (abs_le.mp (htrack z hz e he)).1
            linarith
      · calc
          _ ≤ ∑ _ ∈ F, (p z + err z) := Finset.sum_le_sum fun e he => by
            have hh := (abs_le.mp (htrack z hz e he)).2
            linarith
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · simp [hz]
  have h1 := integral_mono ((hP.sub hEr).const_mul (F.card : ℝ)) hH fun z => (ht z).1
  have h2 := integral_mono hH ((hP.add hEr).const_mul (F.card : ℝ)) fun z => (ht z).2
  change (∫ z, (F.card : ℝ) * (P z - E z) ∂μ) ≤ ∫ z, H z ∂μ at h1
  change (∫ z, H z ∂μ) ≤ ∫ z, (F.card : ℝ) * (P z + E z) ∂μ at h2
  rw [integral_const_mul, integral_sub hP hEr] at h1
  rw [integral_const_mul, integral_add hP hEr] at h2
  dsimp [P, E, H] at h1 h2
  rw [integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic] at h1 h2
  apply abs_le.mpr
  constructor <;> linarith


/-- The early-clock mean-field codegree curve yields precisely log(1/p)
    per seed edge for p = (1+2 n s)^(-1/2). This computes the reference
    exposure only; actual tracking is supplied separately. -/
theorem early_model_exposure (N s : ℝ) (hN : 0 ≤ N) (hs : 0 ≤ s) :
    (∫ x in (0 : ℝ)..s, N / (1 + 2 * N * x)) = Real.log (1 + 2 * N * s) / 2 := by
  let g (x : ℝ) := 1 + 2 * N * x
  have hpos (x : ℝ) (hx : x ∈ Set.uIcc 0 s) : 0 < g x := by
    rw [Set.uIcc_of_le hs] at hx
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (by norm_num) hN) hx.1)
  have hg' (x : ℝ) : HasDerivAt g (2 * N) x := by
    have H := ((hasDerivAt_id x).const_mul (2 * N)).const_add 1
    simpa [g] using H
  have hlog (x : ℝ) (hx : x ∈ Set.uIcc 0 s) :
      HasDerivAt (fun x => (1/2 : ℝ) * Real.log (g x)) (N / g x) x := by
    have H := ((Real.hasDerivAt_log (hpos x hx).ne').comp x (hg' x)).const_mul (1/2)
    convert H using 1 <;> first | rfl | ring
  have hgcont : Continuous g := by unfold g; fun_prop
  have hcont : ContinuousOn (fun x => N / g x) (Set.uIcc 0 s) :=
    continuousOn_const.div hgcont.continuousOn fun x hx => (hpos x hx).ne'
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hcont.intervalIntegrable
  simpa [g, div_eq_mul_inv, mul_comm] using hh

/-- The same reference exposure as an integral under the actual uniform
    [0,1] priority law, stopped at s. -/
theorem early_uniform_model_exposure (N s : ℝ) (hN : 0 ≤ N) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ x in Iic s, N / (1 + 2 * N * x) ∂volume.restrict (Icc (0 : ℝ) 1)) =
      Real.log (1 + 2 * N * s) / 2 := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hs1⟩⟩
  rw [hset, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hs]
  exact early_model_exposure N s hN hs

end ClockTracking

/-- For an unprotected arm, excluding all seed-touching proposals changes
    its live incidence by at most |F|. A removed proposal can be charged
    injectively to one of its other seed edges. -/
theorem ordinaryIncidence_deficit (T : Finset Offer) (g : Graph) (F : Finset Edge)
    (e : Edge) (he : e ∉ F) :
    ordinaryIncidence (ordinaryChoices T g F) e ≤ (trackingWedges T g e).card ∧
    (trackingWedges T g e).card ≤ ordinaryIncidence (ordinaryChoices T g F) e + F.card := by
  classical
  let A := (ordinaryChoices T g F).filter fun t => e ∈ t.edges
  let B := trackingWedges T g e
  have hAB : A ⊆ B := by
    intro t ht
    simp only [A, B, ordinaryChoices, trackingWedges, Finset.mem_filter] at ht ⊢
    exact ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hw (t : ↥(B \ A)) : ∃ f ∈ t.val.edges, f ∈ F := by
    obtain ⟨htB,htA⟩ := Finset.mem_sdiff.mp t.property
    have h := Finset.mem_filter.mp htB
    have hf : touches F.toList t.val = true := by
      cases htouch : touches F.toList t.val
      · exact (htA (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨h.1,h.2.1,htouch⟩,h.2.2⟩)).elim
      · rfl
    simpa only [Finset.mem_toList] using touches_iff.mp hf
  let arm (t : Offer) : Edge := if ht : t ∈ B \ A then (hw ⟨t,ht⟩).choose else e
  have ha (t : Offer) (ht : t ∈ B \ A) : arm t ∈ t.edges ∧ arm t ∈ F := by
    simp only [arm, dite_eq_left ht]
    exact (hw ⟨t,ht⟩).choose_spec
  have hcard : (B \ A).card ≤ F.card := by
    apply Finset.card_le_card_of_injOn arm
    · exact fun t ht => (ha t ht).2
    · intro t ht u hu hh
      have het : e ∈ t.edges := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.2
      have heu : e ∈ u.edges := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2.2
      have hne : e ≠ arm t := fun h => he (h ▸ (ha t ht).2)
      exact offer_eq_of_two_edges hne het (ha t ht).1 heu (hh.symm ▸ (ha u hu).1)
  rw [Finset.card_sdiff_of_subset hAB] at hcard
  change A.card ≤ B.card ∧ B.card ≤ A.card + F.card
  exact ⟨Finset.card_le_card hAB, by omega⟩

/-- Rooted wedges with at least one additional protected edge. The same
    two-edge injection bounds this exceptional part by |F| per root. -/
theorem protected_arm_wedges_card (T : Finset Offer) (g : Graph) (F : Finset Edge) (e : Edge) :
    ((trackingWedges T g e).filter (fun t => wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F)).card
      ≤ F.card := by
  let B := (trackingWedges T g e).filter (fun t => wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F)
  let arm (t : Offer) : Edge := if wedgeArm₁ e t ∈ F then wedgeArm₁ e t else wedgeArm₂ e t
  have hArm (t : Offer) (het : e ∈ t.edges) :
      wedgeArm₁ e t ∈ t.edges ∧ wedgeArm₂ e t ∈ t.edges ∧
      e ≠ wedgeArm₁ e t ∧ e ≠ wedgeArm₂ e t := by
    have hab := ne_of_lt t.ab
    have hbc := ne_of_lt t.bc
    simp only [Offer.edges, List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl <;>
      simp [Offer.edges, wedgeArm₁, wedgeArm₂, hab, hbc, Ne.symm hab, Ne.symm hbc]
  have ha (t : Offer) (ht : t ∈ B) : arm t ∈ F ∧ arm t ∈ t.edges ∧ e ≠ arm t := by
    obtain ⟨ht1,ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1,h2,h3,h4⟩ := hArm t (Finset.mem_filter.mp ht1).2.2
    by_cases h : wedgeArm₁ e t ∈ F
    · simp [arm, h, h1, h3]
    · simp [arm, h, h2, h4, ht2.resolve_left h]
  apply Finset.card_le_card_of_injOn arm
  · exact fun t ht => (ha t ht).1
  · intro t ht u hu hh
    have het : e ∈ t.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2
    have heu : e ∈ u.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
    exact offer_eq_of_two_edges (ha t ht).2.2 het (ha t ht).2.1 heu
      (hh.symm ▸ (ha u hu).2.1)


theorem ordinaryIncidence_le_tracking (T : Finset Offer) (g : Graph) (F : Finset Edge) (e : Edge) :
    ordinaryIncidence (ordinaryChoices T g F) e ≤ (trackingWedges T g e).card := by
  apply Finset.card_le_card
  intro t ht
  simp only [ordinaryChoices, trackingWedges, Finset.mem_filter] at ht ⊢
  exact ⟨ht.1.1, ht.1.2.1, ht.2⟩

/-- Robust drift on a tracked graph. One must remove wedges with protected
    arms from the lower bound; there are at most |F| of them. For the
    remaining wedges each allowed arm incidence loses at most |F|
    compared to the actual graph codegree. -/
theorem ordinary_wedge_loss_robust_tracking (T : Finset Offer) (g : Graph)
    (F : Finset Edge) (e : Edge) (he : e ∈ F) (L U : ℕ)
    (ht : ∀ t ∈ trackingWedges T g e,
      L ≤ (trackingWedges T g (wedgeArm₁ e t)).card ∧
      L ≤ (trackingWedges T g (wedgeArm₂ e t)).card ∧
      (trackingWedges T g (wedgeArm₁ e t)).card ≤ U ∧
      (trackingWedges T g (wedgeArm₂ e t)).card ≤ U) :
    ((trackingWedges T g e).card - F.card) * (2 * (L - F.card)) ≤
      (∑ u ∈ ordinaryChoices T g F, (killedWedges T g e u).card) ∧
    (∑ u ∈ ordinaryChoices T g F, (killedWedges T g e u).card) ≤
      (trackingWedges T g e).card * (2 * U) := by
  classical
  let B := trackingWedges T g e
  let A := ordinaryChoices T g F
  let good := B.filter fun t => ¬(wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F)
  let d (t : Offer) := ordinaryIncidence A (wedgeArm₁ e t) + ordinaryIncidence A (wedgeArm₂ e t)
  have hgcard : B.card - F.card ≤ good.card := by
    let bad := B.filter fun t => wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F
    have hbad : bad.card ≤ F.card := protected_arm_wedges_card T g F e
    have heq : good = B \ bad := by
      ext t
      simp only [good,bad, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change B.card - F.card ≤ B.card - bad.card
    omega
  rw [ordinary_total_wedge_loss T g F e he]
  change (B.card - F.card) * (2 * (L - F.card)) ≤
    (∑ t ∈ B, d t) ∧ (∑ t ∈ B, d t) ≤ B.card * (2 * U)
  constructor
  · calc
      _ ≤ good.card * (2 * (L - F.card)) := Nat.mul_le_mul_right _ hgcard
      _ = ∑ _ ∈ good, 2 * (L - F.card) := by simp [Finset.sum_const]
      _ ≤ ∑ t ∈ good, d t := Finset.sum_le_sum fun t h => by
        obtain ⟨hB, hn⟩ := Finset.mem_filter.mp h
        have h1 := (ordinaryIncidence_deficit T g F (wedgeArm₁ e t) (fun h => hn (Or.inl h))).2
        have h2 := (ordinaryIncidence_deficit T g F (wedgeArm₂ e t) (fun h => hn (Or.inr h))).2
        have hT := ht t hB
        dsimp only [d, A]
        omega
      _ ≤ ∑ t ∈ B, d t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.zero_le _
  · calc
      _ ≤ ∑ _ ∈ B, 2 * U := Finset.sum_le_sum fun t h => by
        have h1 := ordinaryIncidence_le_tracking T g F (wedgeArm₁ e t)
        have h2 := ordinaryIncidence_le_tracking T g F (wedgeArm₂ e t)
        have hT := ht t h
        dsimp only [d, A]
        omega
      _ = _ := by simp [Finset.sum_const]


/-- Pair codegree does not require the root edge itself to be present.
    The arms are the only resources required. -/
noncomputable def allPairWedges (T : Finset Offer) (g : Graph) (e : Edge) : Finset Offer :=
  T.filter fun t => e ∈ t.edges ∧ wedgeArm₁ e t ∈ g ∧ wedgeArm₂ e t ∈ g

theorem allPairWedges_eq_live (T : Finset Offer) (g : Graph) (e : Edge) (he : e ∈ g) :
    allPairWedges T g e = trackingWedges T g e := by
  ext t
  simp only [allPairWedges, trackingWedges, Finset.mem_filter]
  constructor
  · rintro ⟨hT,het,h1,h2⟩
    refine ⟨hT, eligible_iff_edges.mpr ?_, het⟩
    intro f hf
    have hh : f ∈ ({e,wedgeArm₁ e t,wedgeArm₂ e t} : Finset Edge) :=
      (wedge_arms t e het).1 ▸ List.mem_toFinset.mpr hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> assumption
  · rintro ⟨hT,hel,het⟩
    have ha := (wedge_arms t e het).1
    exact ⟨hT,het, eligible_iff_edges.mp hel _ (List.mem_toFinset.mp (ha.symm ▸ (by simp))),
      eligible_iff_edges.mp hel _ (List.mem_toFinset.mp (ha.symm ▸ (by simp)))⟩

noncomputable def allPairKilled (T : Finset Offer) (g : Graph) (e : Edge) (u : Offer) :
    Finset Offer :=
  (allPairWedges T g e).filter fun t => wedgeArm₁ e t ∈ u.edges ∨ wedgeArm₂ e t ∈ u.edges

theorem removed_edge_mem_iff (g : Graph) (hg : g.Nodup) (u : Offer) (f : Edge) :
    f ∈ removeOffer g u ↔ f ∈ g ∧ f ∉ u.edges := by
  constructor
  · intro h
    exact ⟨mem_of_mem_remove h, fun hu => not_mem_remove_of_touched hg hu h⟩
  · rintro ⟨h,hn⟩
    exact remove_preserves_untouched h hn

theorem allPairKilled_card (T : Finset Offer) (g : Graph) (hg : g.Nodup) (e : Edge) (u : Offer) :
    (allPairKilled T g e u).card =
      (allPairWedges T g e).card - (allPairWedges T (removeOffer g u) e).card := by
  have h : allPairKilled T g e u = allPairWedges T g e \ allPairWedges T (removeOffer g u) e := by
    ext t
    simp only [allPairKilled, allPairWedges, Finset.mem_filter, Finset.mem_sdiff, removed_edge_mem_iff g hg]
    tauto
  rw [h, Finset.card_sdiff_of_subset]
  intro t ht
  simp only [allPairWedges, Finset.mem_filter, removed_edge_mem_iff g hg] at ht ⊢
  tauto

/-- Both arms can be hit by the same allowed proposal only when the wedge
    itself is a current allowed triangle. The corrective factor is exactly
    one, and vanishes for protected roots or absent root edges. -/
theorem allPair_armIntersection_card (A : Finset Offer) (t : Offer) (e : Edge)
    (he : e ∈ t.edges) :
    ((A.filter fun u => wedgeArm₁ e t ∈ u.edges) ∩
      (A.filter fun u => wedgeArm₂ e t ∈ u.edges)).card = if t ∈ A then 1 else 0 := by
  classical
  have hA := wedge_arms t e he
  have hf : wedgeArm₁ e t ∈ t.edges := List.mem_toFinset.mp (hA.1.symm ▸ (by simp))
  have hh : wedgeArm₂ e t ∈ t.edges := List.mem_toFinset.mp (hA.1.symm ▸ (by simp))
  have hset : ((A.filter fun u => wedgeArm₁ e t ∈ u.edges) ∩
      (A.filter fun u => wedgeArm₂ e t ∈ u.edges)) = if t ∈ A then {t} else ∅ := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter]
    by_cases ht : t ∈ A
    · simp only [ht, ite_true, Finset.mem_singleton]
      constructor
      · intro h
        exact offer_eq_of_two_edges hA.2 h.1.2 h.2.2 hf hh
      · rintro rfl
        exact ⟨⟨ht,hf⟩,⟨ht,hh⟩⟩
    · simp only [ht, ite_false, Finset.notMem_empty, iff_false]
      intro h
      exact ht ((offer_eq_of_two_edges hA.2 h.1.2 h.2.2 hf hh) ▸ h.1.1)
  rw [hset]
  split <;> simp_all

/-- Exact one-step total decrement for an arbitrary pair, with the
    same-triangle duplication explicitly corrected. -/
theorem allPair_total_loss (T : Finset Offer) (g : Graph) (F : Finset Edge) (e : Edge) :
    (∑ u ∈ ordinaryChoices T g F, (allPairKilled T g e u).card) =
      ∑ t ∈ allPairWedges T g e,
        (ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₁ e t) +
          ordinaryIncidence (ordinaryChoices T g F) (wedgeArm₂ e t) -
          if t ∈ ordinaryChoices T g F then 1 else 0) := by
  classical
  let A := ordinaryChoices T g F
  let B := allPairWedges T g e
  have h (u : Offer) : (allPairKilled T g e u).card =
      ∑ t ∈ B, if wedgeArm₁ e t ∈ u.edges ∨ wedgeArm₂ e t ∈ u.edges then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [allPairKilled, B]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hset : A.filter (fun u => wedgeArm₁ e t ∈ u.edges ∨ wedgeArm₂ e t ∈ u.edges) =
      (A.filter fun u => wedgeArm₁ e t ∈ u.edges) ∪ (A.filter fun u => wedgeArm₂ e t ∈ u.edges) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hset, Finset.card_union, allPair_armIntersection_card A t e (Finset.mem_filter.mp ht).2.1]
  rfl


private theorem wedge_arms_not_root (t : Offer) (e : Edge) (he : e ∈ t.edges) :
    e ≠ wedgeArm₁ e t ∧ e ≠ wedgeArm₂ e t := by
  have hab := ne_of_lt t.ab
  have hbc := ne_of_lt t.bc
  simp only [Offer.edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    simp [wedgeArm₁, wedgeArm₂, hab, hbc, Ne.symm hab, Ne.symm hbc]

theorem allPairKilled_card_le_three (T : Finset Offer) (g : Graph) (e : Edge) (u : Offer) :
    (allPairKilled T g e u).card ≤ 3 := by
  classical
  let B := allPairKilled T g e u
  let arm (t : Offer) := if wedgeArm₁ e t ∈ u.edges then wedgeArm₁ e t else wedgeArm₂ e t
  have h (t : Offer) (ht : t ∈ B) : arm t ∈ u.edges ∧ arm t ∈ t.edges ∧ e ≠ arm t := by
    obtain ⟨hB,hHit⟩ := Finset.mem_filter.mp ht
    have hE := (Finset.mem_filter.mp hB).2.1
    have hset := (wedge_arms t e hE).1
    have hnae := wedge_arms_not_root t e hE
    have h1 : wedgeArm₁ e t ∈ t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
    have h2 : wedgeArm₂ e t ∈ t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
    by_cases hh : wedgeArm₁ e t ∈ u.edges
    · simp [arm, hh, h1,hnae.1]
    · simp [arm, hh, hHit.resolve_left hh,h2,hnae.2]
  have hc : B.card ≤ (offerEdges u).card := by
    apply Finset.card_le_card_of_injOn arm
    · exact fun t ht => (mem_offerEdges u _).mpr (h t ht).1
    · intro t ht v hv hv'
      have htE := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      have hvE := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
      exact offer_eq_of_two_edges (h t ht).2.2 htE (h t ht).2.1 hvE (hv'.symm ▸ (h v hv).2.1)
  exact hc.trans_eq (card_offerEdges u)

theorem allPair_secondMoment_le (T : Finset Offer) (g : Graph) (F : Finset Edge) (e : Edge) :
    (∑ u ∈ ordinaryChoices T g F, (allPairKilled T g e u).card ^ 2) ≤
       3 * ∑ u ∈ ordinaryChoices T g F, (allPairKilled T g e u).card := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  simpa [pow_two] using Nat.mul_le_mul_right (allPairKilled T g e u).card
    (allPairKilled_card_le_three T g e u)

/-- All genuinely eligible triangles before the ordinary veto. -/
noncomputable def liveProposals (T : Finset Offer) (g : Graph) : Finset Offer :=
  T.filter (Eligible g)

theorem liveProposals_card_via_codegrees (T : Finset Offer) (g : Graph) :
    (∑ e ∈ g.toFinset, ((trackingWedges T g e).card : ℝ)) =
      3 * ((liveProposals T g).card : ℝ) := by
  classical
  let A := liveProposals T g
  have h (e : Edge) : trackingWedges T g e = A.filter (fun t => e ∈ offerEdges t) := by
    ext t
    simp [trackingWedges, A, liveProposals, mem_offerEdges, and_assoc]
  simp only [h]
  have hcount (e : Edge) : ((A.filter (fun t => e ∈ offerEdges t)).card : ℝ) =
      ∑ _ ∈ A.filter (fun t => e ∈ offerEdges t), (1 : ℝ) := by simp
  simp_rw [hcount]
  rw [seed_weighted_wedge_sum]
  have hs (t : Offer) (ht : t ∈ A) : targetMultiplicity g.toFinset t = 3 := by
    have hl := eligible_iff_edges.mp (Finset.mem_filter.mp ht).2
    unfold targetMultiplicity
    rw [Finset.inter_eq_left.mpr (fun e he => List.mem_toFinset.mpr (hl e ((mem_offerEdges _ _).mp he))),
      card_offerEdges]
  calc
    _ = ∑ _ ∈ A, (3 : ℝ) := Finset.sum_congr rfl (fun t ht => by simp [hs t ht])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The forbidden ordinary proposals are covered by the live seed-rooted
    wedges. This controls denominator loss without treating seed events as
    independent. -/
theorem ordinary_totalChoices_deficit (T : Finset Offer) (g : Graph) (F : Finset Edge) :
    (ordinaryChoices T g F).card ≤ (liveProposals T g).card ∧
      (liveProposals T g).card ≤
        (ordinaryChoices T g F).card + ∑ e ∈ F, (trackingWedges T g e).card := by
  classical
  let A := ordinaryChoices T g F
  let B := liveProposals T g
  have hsub : A ⊆ B := by
    intro t ht
    simp only [A, B, ordinaryChoices, liveProposals, Finset.mem_filter] at ht ⊢
    exact ⟨ht.1,ht.2.1⟩
  have hcover : B \ A ⊆ F.biUnion (trackingWedges T g) := by
    intro t ht
    obtain ⟨htB, htA⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨hT, hl⟩ := Finset.mem_filter.mp htB
    have hh : touches F.toList t = true := by
      cases ht' : touches F.toList t
      · exact (htA (Finset.mem_filter.mpr ⟨hT,hl,ht'⟩)).elim
      · rfl
    obtain ⟨e, he1,he2⟩ := touches_iff.mp hh
    exact Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_toList.mp he2, Finset.mem_filter.mpr ⟨hT,hl,he1⟩⟩
  have hdiff := le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  rw [Finset.card_sdiff_of_subset hsub] at hdiff
  change A.card ≤ B.card ∧ B.card ≤ A.card + ∑ e ∈ F, (trackingWedges T g e).card
  exact ⟨Finset.card_le_card hsub, by omega⟩


/-- Even for a missing root edge, at most |F| of its current wedges have a
    protected arm. -/
theorem allPair_protectedArm_card (T : Finset Offer) (g : Graph) (F : Finset Edge) (e : Edge) :
    ((allPairWedges T g e).filter (fun t => wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F)).card
      ≤ F.card := by
  let B := (allPairWedges T g e).filter (fun t => wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F)
  let arm (t : Offer) : Edge := if wedgeArm₁ e t ∈ F then wedgeArm₁ e t else wedgeArm₂ e t
  have ha (t : Offer) (ht : t ∈ B) : arm t ∈ F ∧ arm t ∈ t.edges ∧ e ≠ arm t := by
    obtain ⟨ht1,ht2⟩ := Finset.mem_filter.mp ht
    have hE := (Finset.mem_filter.mp ht1).2.1
    have hset := (wedge_arms t e hE).1
    obtain ⟨h3,h4⟩ := wedge_arms_not_root t e hE
    have h1 : wedgeArm₁ e t ∈ t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
    have h2 : wedgeArm₂ e t ∈ t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
    by_cases h : wedgeArm₁ e t ∈ F
    · simp [arm,h,h1,h3]
    · simp [arm,h,h2,h4,ht2.resolve_left h]
  apply Finset.card_le_card_of_injOn arm
  · exact fun t ht => (ha t ht).1
  · intro t ht u hu h
    have hE := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
    have hU := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    exact offer_eq_of_two_edges (ha t ht).2.2 hE (ha t ht).2.1 hU (h.symm ▸ (ha u hu).2.1)

/-- Numerator bounds for the common-neighbor drift on every vertex pair.
    They depend only on the current actual graph's all-pair codegree
    envelope, the book size, and the exact shared-deletion correction.
    Divide by the actual allowed triangle count for the one-step mean. -/
theorem allPair_loss_robust_tracking (T : Finset Offer) (g : Graph)
    (F : Finset Edge) (e : Edge) (L U : ℕ)
    (ht : ∀ f ∈ g, L ≤ (allPairWedges T g f).card ∧ (allPairWedges T g f).card ≤ U) :
    ((allPairWedges T g e).card - F.card) * (2 * (L - F.card) - 1) ≤
      (∑ u ∈ ordinaryChoices T g F, (allPairKilled T g e u).card) ∧
    (∑ u ∈ ordinaryChoices T g F, (allPairKilled T g e u).card) ≤
      (allPairWedges T g e).card * (2 * U) := by
  classical
  let B := allPairWedges T g e
  let A := ordinaryChoices T g F
  let bad := B.filter fun t => wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F
  let good := B.filter fun t => ¬(wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F)
  let d (t : Offer) := ordinaryIncidence A (wedgeArm₁ e t) + ordinaryIncidence A (wedgeArm₂ e t)
        - if t ∈ A then 1 else 0
  have hgood : B.card - F.card ≤ good.card := by
    have hb : bad.card ≤ F.card := allPair_protectedArm_card T g F e
    have hset : good = B \ bad := by
      ext v
      simp only [good,bad, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hset, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change B.card - F.card ≤ B.card - bad.card
    omega
  rw [allPair_total_loss]
  change (B.card - F.card) * (2 * (L - F.card) - 1) ≤ (∑ t ∈ B, d t) ∧
    (∑ t ∈ B, d t) ≤ B.card * (2 * U)
  have htrack {t : Offer} (hm : t ∈ B) :
      (L ≤ (trackingWedges T g (wedgeArm₁ e t)).card ∧
        (trackingWedges T g (wedgeArm₁ e t)).card ≤ U) ∧
      (L ≤ (trackingWedges T g (wedgeArm₂ e t)).card ∧
        (trackingWedges T g (wedgeArm₂ e t)).card ≤ U) := by
    obtain ⟨_,_,h1,h2⟩ := Finset.mem_filter.mp hm
    have h1' := ht _ h1
    have h2' := ht _ h2
    rw [allPairWedges_eq_live T g _ h1] at h1'
    rw [allPairWedges_eq_live T g _ h2] at h2'
    exact ⟨h1', h2'⟩
  constructor
  · calc
      _ ≤ good.card * (2 * (L - F.card) - 1) := Nat.mul_le_mul_right _ hgood
      _ = ∑ _ ∈ good, (2 * (L - F.card) - 1) := by simp [Finset.sum_const]
      _ ≤ ∑ t ∈ good, d t := Finset.sum_le_sum fun t h => by
        obtain ⟨hB, hn⟩ := Finset.mem_filter.mp (show t ∈ B.filter (fun t => ¬(wedgeArm₁ e t ∈ F ∨ wedgeArm₂ e t ∈ F)) from h)
        have h1 := (ordinaryIncidence_deficit T g F (wedgeArm₁ e t) (fun h => hn (Or.inl h))).2
        have h2 := (ordinaryIncidence_deficit T g F (wedgeArm₂ e t) (fun h => hn (Or.inr h))).2
        obtain ⟨⟨ha,_⟩,⟨hb,_⟩⟩ := htrack hB
        dsimp only [d, A]
        split <;> omega
      _ ≤ ∑ t ∈ B, d t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.zero_le _
  · calc
      _ ≤ ∑ _ ∈ B, 2 * U := Finset.sum_le_sum fun t h => by
        have h1 := ordinaryIncidence_le_tracking T g F (wedgeArm₁ e t)
        have h2 := ordinaryIncidence_le_tracking T g F (wedgeArm₂ e t)
        obtain ⟨⟨_,ha⟩,⟨_,hb⟩⟩ := htrack h
        dsimp only [d,A]
        omega
      _ = _ := by simp [Finset.sum_const]


/-- Conditional Bennett-type bound for the exact ordinary kernel. The only
    inputs are uniform selection among the actually eligible allowed
    triangles and the proved killed-wedge count cap of three. -/
theorem allPair_conditional_mgf (T : Finset Offer) (g : Graph)
    (F : Finset Edge) (e : Edge)
    (hA : (ordinaryChoices T g F).Nonempty) (θ : ℝ) :
    let A := ordinaryChoices T g F;
    let X := fun u => ((allPairKilled T g e u).card : ℝ);
    let d := (∑ u ∈ A, X u) / (A.card : ℝ);
    (∑ u ∈ A, Real.exp (θ * (X u - d))) / (A.card : ℝ) ≤
      Real.exp (((Real.exp (θ * 3) - 1) / 3 - θ) * d) := by
  dsimp only
  let A := ordinaryChoices T g F
  let X := fun u => ((allPairKilled T g e u).card : ℝ)
  let n := (A.card : ℝ)
  let d := (∑ u ∈ A, X u) / n
  let c := (Real.exp (θ * 3) - 1) / 3
  have hn : 0 < n := by
    change (0 : ℝ) < ((ordinaryChoices T g F).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  change (∑ u ∈ A, Real.exp (θ * (X u - d))) / n ≤ Real.exp ((c-θ)*d)
  have he (u : Offer) : Real.exp (θ * X u) ≤ 1 + c * X u := by
    have hx0 : 0 ≤ X u := Nat.cast_nonneg _
    have hx3 : X u ≤ 3 := by
      change ((allPairKilled T g e u).card : ℝ) ≤ (3 : ℝ)
      exact_mod_cast allPairKilled_card_le_three T g e u
    have hf := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (θ*3))
      (show 0 ≤ 1 - X u / 3 by linarith) (show 0 ≤ X u / 3 by linarith)
      (show (1-X u/3) + X u/3 = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hf
    have ha : X u / 3 * (θ * 3) = θ * X u := by ring
    rw [ha] at hf
    exact hf.trans_eq (by dsimp [c]; ring)
  have hs := Finset.sum_le_sum (s := A) (fun u _ => he u)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hs' : (∑ u ∈ A, Real.exp (θ * X u)) / n ≤ 1 + c * d := by
    apply (div_le_iff₀ hn).mpr
    convert hs using 1
    change (1 + c * ((∑ u ∈ A, X u) / n)) * n = n + c * ∑ u ∈ A, X u
    calc
      _ = n + (n * n⁻¹) * (c * ∑ u ∈ A, X u) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt hn), one_mul]

  have hfact :
      (∑ u ∈ A, Real.exp (θ * (X u - d))) / n =
        Real.exp (-θ*d) * ((∑ u ∈ A, Real.exp (θ * X u)) / n) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfact]
  apply (mul_le_mul_of_nonneg_left (hs'.trans (by simpa [add_comm] using Real.add_one_le_exp (c*d)))
    (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end JSP960.RemovalTerminalLaw
