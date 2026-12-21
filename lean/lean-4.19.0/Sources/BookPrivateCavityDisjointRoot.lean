module

public import BookPrivateCavityPairCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open MeasureTheory Set
open JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.CandidateIntegral
open JSP960.BookSingleSurvival.CandidateMarginal
open JSP960.BookSingleSurvival.PreparedCalibration
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}

/-- Exact legal split, also allowing a multifocus call whose catalogue has
already removed every face shared between two of its focus edges. -/
def DisjointFocus (hw : ∀ a ∈ os.toFinset, Eligible g a) (c : Call Root g os L) : Prop :=
    ∀ ⦃e f : CutEdge g⦄, e ∈ c.focus → f ∈ c.focus → e ≠ f →
      Disjoint (hostPrivateOffers hw c e) (hostPrivateOffers hw c f)

theorem eager_child_focus_of_disjoint (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hc : DisjointFocus hw c)
    (e : CutEdge g) (he : e ∈ c.focus) (a : CutFace os.toFinset)
    (ha : a ∈ hostPrivateOffers hw c e) :
    let C := physicalCatalog g os.toFinset hw
    (nextCall (c,a)).focus = {C.left e a, C.right e a} := by
  classical
  let C := physicalCatalog g os.toFinset hw
  have ha' := (in_hostPrivateOffers hw c e a).mp ha
  have hh := (mem_physicalFace g os.toFinset hw a e).mpr ha'.2
  have hcut : (physicalFace g os.toFinset hw a).erase e = {C.left e a, C.right e a} :=
    (cutCatalog_children _ _ _ _ _ hh).1
  change (nextCall (c,a)).focus = _
  rw [← hcut]
  ext f
  simp only [nextCall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    physicalFocus_mem_iff c f, mem_physicalFace, mem_faceEdges]
  constructor
  · intro h
    exact ⟨fun hfe => h.2 (hfe ▸ he),h.1⟩
  · rintro ⟨hne,hf⟩
    refine ⟨hf,?_⟩
    intro hff
    exact Finset.disjoint_left.mp (hc hff he hne)
      ((in_hostPrivateOffers hw c f a).mpr ⟨ha'.1, mem_faceEdges.mpr hf⟩) ha

noncomputable def eagerDisjointEquiv (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hc : DisjointFocus hw c) :
    (Σ e : c.focus, hostPrivateOffers hw c e.1) ≃ {o // o ∈ catalog c} := by
  classical
  let fn : (Σ e : c.focus, hostPrivateOffers hw c e.1) → {o // o ∈ catalog c} :=
    fun p => ⟨(c,p.2.1), (candidate_exact_union hw c p.2.1).mpr ⟨p.1,p.1.2,p.2.2⟩⟩
  apply Equiv.ofBijective fn
  constructor
  · intro i j hij
    have ha : i.2.1 = j.2.1 := congrArg (fun o : {o // o ∈ catalog c} => o.1.2) hij
    have he : i.1 = j.1 := by
      apply Subtype.ext
      by_contra hx
      have hd := hc i.1.2 j.1.2 hx
      exact Finset.disjoint_left.mp hd i.2.2 (ha.symm ▸ j.2.2)
    cases i with
    | mk ei ai =>
      cases j with
      | mk ej aj =>
        dsimp at he ha
        subst ej
        have hh : ai = aj := Subtype.ext ha
        subst aj
        rfl
  · intro o
    have ho := (catalog_mem.mp o.2).1
    have ho' : (c,o.1.2) ∈ catalog c := by
      have hh : o.1 = (c,o.1.2) := Prod.ext ho rfl
      exact hh ▸ o.2
    obtain ⟨e,he,ha⟩ := (candidate_exact_union hw c o.1.2).mp ho'
    exact ⟨⟨⟨e,he⟩,⟨o.1.2,ha⟩⟩,Subtype.ext (Prod.ext ho.symm rfl)⟩

@[simp] theorem eagerDisjointEquiv_address
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (c : Call Root g os L)
    (hc : DisjointFocus hw c) (p : Σ e : c.focus, hostPrivateOffers hw c e.1) :
    (eagerDisjointEquiv hw c hc p).1 = (c,p.2.1) := rfl


set_option maxHeartbeats 500000 in
theorem physical_eager_probability_of_disjoint [Fintype Root]
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (n : ℕ) :
    ∀ (c : Call Root g os L), DisjointFocus hw c →
      (n = 0 ∨ c.history.back.length + (n-1) ≤ L) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        (Measure.pi (fun _ : Address Root g os L => clockMeasure))
          {get | ((callScan c n t).run get).2 = true} = physicalTapePass hw c n t := by
  classical
  induction n with
  | zero =>
    intro c hc hcap t ht
    simp [callScan, JSP960.BookSingleSurvival.Eager.scanner,
      JSP960.BookSingleSurvival.Program.run, physicalTapePass, Catalog.tapeSurvives]
  | succ n ih =>
    intro c hc hcap t ht
    have hcap' : c.history.back.length + n ≤ L := by simpa using hcap
    let C := physicalCatalog g os.toFinset hw
    rw [private_call_recursion clockMeasure c n hcap', physicalTapePass_product hw c _ _ ht]
    rw [← Fintype.prod_sigma']
    let A (o : {o // o ∈ catalog c}) : ℝ≥0∞ :=
      1 - ∫⁻ x in Iio t, (Measure.pi (fun _ : {q : Address Root g os L // q ≠ o.1} =>
        clockMeasure)) {rest | childPass o.1 n x rest} ∂clockMeasure
    let B (p : Σ e : c.focus, hostPrivateOffers hw c e.1) : ℝ≥0∞ :=
      1 - ENNReal.ofReal (C.depthHit (n+1) p.1.1 p.2.1 t)
    have h (o : {o // o ∈ catalog c}) : A o = B ((eagerDisjointEquiv hw c hc).symm o) := by
      obtain ⟨p,rfl⟩ := (eagerDisjointEquiv hw c hc).surjective o
      rw [Equiv.symm_apply_apply]
      simp only [A, B, eagerDisjointEquiv_address]
      apply congrArg (fun y : ℝ≥0∞ => 1 - y)
      let e := p.1.1
      let a := p.2.1
      change (∫⁻ x in Iio t, _ ∂clockMeasure) = ENNReal.ofReal (C.depthHit (n+1) e a t)
      have hPa : a ∈ hostPrivateOffers hw c e := p.2.2
      let d := nextCall (c,a)
      have hfocus : d.focus = {C.left e a, C.right e a} :=
        eager_child_focus_of_disjoint hw c hc e p.1.2 a hPa
      have hp : d.parent = some a := rfl
      have hne : C.left e a ≠ C.right e a :=
        (cutCatalog_children _ _ _ _ _ ((mem_physicalFace g os.toFinset hw a e).mpr
          ((in_hostPrivateOffers hw c e a).mp hPa).2)).2
      have hcapNext : n = 0 ∨ d.history.back.length + (n-1) ≤ L := by
        have hh := next_history_length_bound c a
        change d.history.back.length ≤ c.history.back.length + 1 at hh
        omega
      have hFinish := branch_mass_of_child_masses C n e a t ht (by
        intro b x hx
        exact tape_survival_omit C n b a x hx)
      rw [clock_restrict_strict_eq t ht, ← hFinish, Catalog.branchLaw]
      rw [paired_hit_mass clockMeasure (C.privateTapeLaw n (C.left e a) (some a))
        (C.privateTapeLaw n (C.right e a) (some a)) (C.childEvent n (C.left e a) a)
        (C.childEvent n (C.right e a) a) t (measurable_tape_survival C n _ _)
        (measurable_tape_survival C n _ _)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := clockMeasure) (measurableSet_Ioc (a := (0:ℝ)) (b := t))] with x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le,hx.2.trans ht.2⟩
      have hh := child_full_tape_marginal clockMeasure (c,a) n hcap' x
      rw [ih d (by intro e f he hf hn; exact hostPrivateOffers_disjoint hw d (eager_child_supported c a) he hf hn) hcapNext x hx'] at hh
      calc
        _ = physicalTapePass hw d n x := by
          rw [← hh]
          let S := {q : Address Root g os L // q ≠ (c,a)}
          have hpi (i j : Fintype S) :
              @Measure.pi S (fun _ => ℝ) i _ (fun _ => clockMeasure) =
                @Measure.pi S (fun _ => ℝ) j _ (fun _ => clockMeasure) := by
            cases Subsingleton.elim i j
            rfl
          refine congrArg (fun μ : Measure (S → ℝ) => μ {rest | childPass (c,a) n x rest}) ?_
          apply hpi
        _ = _ := by
          unfold physicalTapePass
          rw [hfocus, hp, Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
          rfl

  
    have heq := Fintype.prod_equiv (eagerDisjointEquiv hw c hc).symm A B h
    refine Eq.trans ?_ heq
    apply Finset.prod_congr
    · ext o; simp only [Finset.mem_univ]
    · intro o _
      unfold A
      refine congrArg (fun y : ℝ≥0∞ => 1 - y) ?_
      apply lintegral_congr
      intro x
      let S := {q : Address Root g os L // q ≠ o.1}
      have hpi (i j : Fintype S) :
          @Measure.pi S (fun _ => ℝ) i _ (fun _ => clockMeasure) =
            @Measure.pi S (fun _ => ℝ) j _ (fun _ => clockMeasure) := by
        cases Subsingleton.elim i j
        rfl
      refine congrArg (fun μ : Measure (S → ℝ) => μ {rest | childPass o.1 n x rest}) ?_
      apply hpi




theorem physical_disjoint_pair_exact [Fintype Root]
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e f : CutEdge g) (hne : e ≠ f)
    (hFocus : c.focus = {e,f}) (hParent : c.parent = none)
    (hSep : Disjoint ((physicalCatalog g os.toFinset hw).offers e)
      ((physicalCatalog g os.toFinset hw).offers f))
    (n : ℕ) (hCap : n = 0 ∨ c.history.back.length + (n-1) ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let C := physicalCatalog g os.toFinset hw
    (callMass c n t).toReal =
      C.survive (C.depthHit n) e t * C.survive (C.depthHit n) f t := by
  classical
  let C := physicalCatalog g os.toFinset hw
  have hc : DisjointFocus hw c := by
    intro a b ha hb hab
    rw [hFocus] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · obtain rfl := Finset.mem_singleton.mp hb
        simpa [hostPrivateOffers,hParent] using hSep
    · obtain rfl := Finset.mem_singleton.mp ha
      rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa [hostPrivateOffers,hParent] using hSep.symm
      · obtain rfl := Finset.mem_singleton.mp hb
        exact (hab rfl).elim
  have hpos (a : CutEdge g) : 0 ≤ C.survive (C.depthHit n) a t := by
    unfold Catalog.survive
    exact Finset.prod_nonneg fun b _ => sub_nonneg.mpr
      ((depthHit_bounds C n a b t ht).2.trans ht.2)
  change (callMass c n t).toReal = _
  unfold callMass
  rw [physical_eager_probability_of_disjoint hw n c hc hCap t ht,
    physicalTapePass,hFocus,hParent,Finset.prod_insert (by simpa using hne),
    Finset.prod_singleton,ENNReal.toReal_mul,tape_survival_root C n e t ht,
    tape_survival_root C n f t ht,ENNReal.toReal_ofReal (hpos e),ENNReal.toReal_ofReal (hpos f)]

end JSP960.BookPrivateCavity

