module

public import BookPrivateCavityHost
public import BookPrivateCavityTape
public import BookSingleSurvivalCandidateMarginal
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Catalog

noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}

noncomputable def hostPrivateOffers (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e : CutEdge g) : Finset (CutFace os.toFinset) :=
  match c.parent with
  | none => (physicalCatalog g os.toFinset hw).offers e
  | some p => ((physicalCatalog g os.toFinset hw).offers e).erase p

theorem in_hostPrivateOffers (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e : CutEdge g) (a : CutFace os.toFinset) :
    a ∈ hostPrivateOffers hw c e ↔ some a ≠ c.parent ∧ e.1 ∈ faceEdges a.1 := by
  cases hp : c.parent <;> simp [hostPrivateOffers, hp, mem_physicalCatalog]

theorem physicalFocus_mem_iff (c : Call Root g os L) (e : CutEdge g) :
    e.1 ∈ physicalFocus c.focus ↔ e ∈ c.focus := by
  unfold physicalFocus
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := Finset.mem_map.mp h
    exact (Subtype.ext he : f = e) ▸ hf
  · exact fun h => Finset.mem_map.mpr ⟨e,h,rfl⟩

theorem candidate_exact_union (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (a : CutFace os.toFinset) :
    (c,a) ∈ catalog c ↔ ∃ e ∈ c.focus, a ∈ hostPrivateOffers hw c e := by
  rw [catalog_mem]
  simp only [true_and]
  constructor
  · rintro ⟨hp,e,he,het⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp he
    refine ⟨v,hv,(in_hostPrivateOffers hw c v a).mpr ⟨?_, mem_faceEdges.mpr het⟩⟩
    intro hc
    exact hp (by simp [physicalCall, ← hc])
  · rintro ⟨e,he,ha⟩
    obtain ⟨hp,hf⟩ := (in_hostPrivateOffers hw c e a).mp ha
    refine ⟨?_,e.1,(physicalFocus_mem_iff c e).mpr he,mem_faceEdges.mp hf⟩
    intro h
    apply hp
    cases hc : c.parent with
    | none => simp [physicalCall, hc] at h
    | some p =>
      have h' : a.1 = p.1 := by simpa [physicalCall,hc] using h
      simp [show a = p from Subtype.ext h']

def supportedFocus (c : Call Root g os L) : Prop :=
  match c.parent with
  | none => c.focus.card ≤ 1
  | some p => ∀ e ∈ c.focus, e.1 ∈ faceEdges p.1

theorem hostPrivateOffers_disjoint (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hc : supportedFocus c)
    {e f : CutEdge g} (he : e ∈ c.focus) (hf : f ∈ c.focus) (hne : e ≠ f) :
    Disjoint (hostPrivateOffers hw c e) (hostPrivateOffers hw c f) := by
  cases hp : c.parent with
  | none =>
    have hcard : c.focus.card ≤ 1 := by simpa [supportedFocus,hp] using hc
    have heq := (Finset.card_le_one.mp hcard) e he f hf
    exact (hne heq).elim
  | some p =>
    have hsub : ∀ e ∈ c.focus, e.1 ∈ faceEdges p.1 := by
      simpa [supportedFocus,hp] using hc
    simpa only [hostPrivateOffers,hp] using
      physical_paired_cut_disjoint g os.toFinset hw p e f hne (hsub e he) (hsub f hf)


theorem unique_eager_owner (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hc : supportedFocus c) (a : CutFace os.toFinset)
    (ha : (c,a) ∈ catalog c) :
    ∃! e, e ∈ c.focus ∧ a ∈ hostPrivateOffers hw c e := by
  obtain ⟨e,he,ha⟩ := (candidate_exact_union hw c a).mp ha
  refine ⟨e,⟨he,ha⟩,?_⟩
  intro f hf
  by_contra hne
  exact Finset.disjoint_left.mp (hostPrivateOffers_disjoint hw c hc hf.1 he hne) hf.2 ha

theorem eager_child_focus (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hc : supportedFocus c)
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
    exact Finset.disjoint_left.mp (hostPrivateOffers_disjoint hw c hc hff he hne)
      ((in_hostPrivateOffers hw c f a).mpr ⟨ha'.1, mem_faceEdges.mpr hf⟩) ha

theorem eager_child_supported (c : Call Root g os L) (a : CutFace os.toFinset) :
    supportedFocus (nextCall (c,a)) := by
  classical
  unfold supportedFocus
  simp only [nextCall, Finset.mem_filter, Finset.mem_univ, true_and, mem_faceEdges]
  exact fun _ h => h.1


noncomputable def eagerCatalogEquiv (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hc : supportedFocus c) :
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
      have hd := hostPrivateOffers_disjoint hw c hc i.1.2 j.1.2 hx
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

@[simp] theorem eagerCatalogEquiv_address
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (c : Call Root g os L)
    (hc : supportedFocus c) (p : Σ e : c.focus, hostPrivateOffers hw c e.1) :
    (eagerCatalogEquiv hw c hc p).1 = (c,p.2.1) := rfl


open MeasureTheory Set
open JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.CandidateIntegral
open JSP960.BookSingleSurvival.CandidateMarginal
open scoped BigOperators ENNReal

noncomputable def physicalTapePass (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  let C := physicalCatalog g os.toFinset hw
  ∏ e ∈ c.focus, (C.privateTapeLaw n e c.parent)
    {x | C.tapeSurvives n e c.parent t x}

theorem physicalTapePass_product (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1) :
    let C := physicalCatalog g os.toFinset hw
    physicalTapePass hw c n t =
      ∏ e : c.focus, ∏ a : hostPrivateOffers hw c e.1, (1 - ENNReal.ofReal (C.depthHit n e.1 a.1 t)) := by
  classical
  let C := physicalCatalog g os.toFinset hw
  change physicalTapePass hw c n t = _
  rw [physicalTapePass, ← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro e _
  have he : hostPrivateOffers hw c e.1 = C.privateOffers e.1 c.parent := by
    cases hp : c.parent <;> simp [hostPrivateOffers, Catalog.privateOffers, hp, C]
  rw [tape_survival_product C n e.1 c.parent t ht, he]
  rw [ENNReal.ofReal_prod_of_nonneg (fun a _ =>
    sub_nonneg.mpr ((depthHit_bounds C n _ _ t ht).2.trans ht.2))]
  rw [← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro a _
  rw [ENNReal.ofReal_sub 1 (depthHit_bounds C n _ _ t ht).1, ENNReal.ofReal_one]

theorem next_history_length_bound (c : Call Root g os L) (a : CutFace os.toFinset) :
    (nextCall (c,a)).history.back.length ≤ c.history.back.length + 1 := by
  classical
  simp [nextCall, History.push]


theorem clock_restrict_strict_eq (t : ℝ) (ht : t ∈ Icc 0 1) :
    clockMeasure.restrict (Iio t) = clockMeasure.restrict (Ioc 0 t) := by
  rw [clockMeasure, Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
  have h : Iio t ∩ Ioc (0 : ℝ) 1 = Ioo 0 t := by
    ext x
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩
  rw [h, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

set_option maxHeartbeats 450000 in
theorem physical_eager_probability [Fintype Root]
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (n : ℕ) :
    ∀ (c : Call Root g os L), supportedFocus c →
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
    let K (o : Address Root g os L) (x : ℝ) : ℝ≥0∞ :=
      (Measure.pi (fun _ : {q : Address Root g os L // q ≠ o} =>
        clockMeasure)) {rest | childPass o n x rest}
    have hKernel (o : Address Root g os L) (hxCap : o.1.history.back.length + n ≤ L)
        (x : ℝ) : K o x =
        (Measure.pi (fun _ : Address Root g os L => clockMeasure))
          {get | ((callScan (nextCall o) n x).run get).2 = true} := by
      dsimp only [K]
      have h0 := child_full_tape_marginal clockMeasure o n hxCap x
      rw [← h0]
      let S := {q : Address Root g os L // q ≠ o}
      have hpi (i j : Fintype S) :
          @Measure.pi S (fun _ => ℝ) i _ (fun _ => clockMeasure) =
          @Measure.pi S (fun _ => ℝ) j _ (fun _ => clockMeasure) := by
        cases Subsingleton.elim i j
        rfl
      refine congrArg (fun μ : Measure (S → ℝ) => μ {rest | childPass o n x rest}) ?_
      apply hpi
    let A (o : {o // o ∈ catalog c}) : ℝ≥0∞ :=
      1 - ∫⁻ x in Iio t, K o.1 x ∂clockMeasure


    let B (p : Σ e : c.focus, hostPrivateOffers hw c e.1) : ℝ≥0∞ :=
      1 - ENNReal.ofReal (C.depthHit (n+1) p.1.1 p.2.1 t)
    have h (o : {o // o ∈ catalog c}) : A o = B ((eagerCatalogEquiv hw c hc).symm o) := by
      obtain ⟨p,rfl⟩ := (eagerCatalogEquiv hw c hc).surjective o
      rw [Equiv.symm_apply_apply]
      simp only [A, B]
      rw [eagerCatalogEquiv_address]
      apply congrArg (fun y : ℝ≥0∞ => 1 - y)
      let e := p.1.1
      let a := p.2.1
      change (∫⁻ x in Iio t, _ ∂clockMeasure) = ENNReal.ofReal (C.depthHit (n+1) e a t)
      have hPa : a ∈ hostPrivateOffers hw c e := p.2.2
      let d := nextCall (c,a)
      have hfocus : d.focus = {C.left e a, C.right e a} :=
        eager_child_focus hw c hc e p.1.2 a hPa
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
      have hh := hKernel (c,p.2.1) hcap' x
      rw [ih d (eager_child_supported c a) hcapNext x hx'] at hh



      rw [hh]





      unfold physicalTapePass
      rw [hfocus, hp, Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
      rfl


    have heq := Fintype.prod_equiv (eagerCatalogEquiv hw c hc).symm A B h
    refine Eq.trans ?_ heq



    apply Finset.prod_congr
    · ext o; simp only [Finset.mem_univ]

    · intro o _
      unfold A K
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


end JSP960.BookPrivateCavity
