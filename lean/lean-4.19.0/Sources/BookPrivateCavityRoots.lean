module

public import BookPrivateCavityEndToEnd
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.BlockAssembly
open JSP960.BookSingleSurvival.Observable
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

abbrev rootOwner (o : Address Root g os L) : Root := o.1.root

def fillRoot [DecidableEq Root] (tag : Root) (v : BlockTape (@rootOwner Root g os L) tag) :
    Address Root g os L → ℝ := fun o => if h : rootOwner o = tag then v ⟨o,h⟩ else 0

omit [Fintype Root] in
theorem fillRoot_measurable [DecidableEq Root] (tag : Root) (o : Address Root g os L) :
    Measurable (fun v : BlockTape (@rootOwner Root g os L) tag => fillRoot tag v o) := by
  unfold fillRoot
  split
  · exact measurable_pi_apply _
  · exact measurable_const

def rootPass (c : Call Root g os L) (n : ℕ) (t : ℝ) :
    Set (Address Root g os L → ℝ) := {x | ((callScan c n t).run x).2 = true}

theorem rootPass_measurable {X : Type*} [MeasurableSpace X] (c : Call Root g os L)
    (n : ℕ) (t : ℝ) (get : X → Address Root g os L → ℝ)
    (hg : ∀ o, Measurable fun x => get x o) :
    MeasurableSet (get ⁻¹' rootPass c n t) := by
  have h := book_run_event_measurable (fun o => catalog (nextCall o)) n [(t,catalog c)]
    get hg (fun r => r.2 = true)
  convert h using 1
  ext x
  exact (book_survives_iff _ _ _ _).trans (by simp [callScan,rootPass]) |>.symm

omit [Fintype Root] in
theorem rootScan_uses_owner (c : Call Root g os L) (n : ℕ) (t : ℝ)
    (x y : Address Root g os L → ℝ) (h : ∀ o, rootOwner o = c.root → x o = y o) :
    (callScan c n t).run x = (callScan c n t).run y := by
  apply run_congr_of_reads
  intro o ho
  apply h
  obtain ⟨p,_,hp⟩ := scanner_read_path c n t x o ho
  exact (congrArg Call.root hp).trans (follow_root c p)

theorem root_mass_on_tags [DecidableEq Root]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (J : Finset Root)
    (c : Root → Call Root g os L) (hc : ∀ tag, (c tag).root = tag)
    (n : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Address Root g os L => μ))
      {x | ∀ tag ∈ J, x ∈ rootPass (c tag) n t} =
      ∏ tag ∈ J, (Measure.pi (fun _ : {o : Address Root g os L // rootOwner o = tag} => μ))
        (fillRoot tag ⁻¹' rootPass (c tag) n t) := by
  let B := BlockTape (@rootOwner Root g os L)
  let K (tag : Root) : Set (B tag) :=
    if tag ∈ J then fillRoot tag ⁻¹' rootPass (c tag) n t else univ
  let E : Set (Address Root g os L → ℝ) := {x | ∀ tag ∈ J, x ∈ rootPass (c tag) n t}
  have hK (tag : Root) : MeasurableSet (K tag) := by
    unfold K
    split
    · exact rootPass_measurable _ _ _ _ (fillRoot_measurable tag)
    · exact MeasurableSet.univ
  have hE : MeasurableSet E := by
    rw [show E = ⋂ (tag) (_ : tag ∈ J), rootPass (c tag) n t by ext x; simp [E]]
    exact MeasurableSet.iInter fun tag => MeasurableSet.iInter fun _ =>
      rootPass_measurable _ _ _ id measurable_pi_apply
  have hPre : flatten (@rootOwner Root g os L) ⁻¹' E = univ.pi K := by
    ext x
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_univ_pi]
    have hs (tag : Root) :
        flatten (@rootOwner Root g os L) x ∈ rootPass (c tag) n t ↔
          fillRoot tag (x tag) ∈ rootPass (c tag) n t := by
      unfold rootPass
      simp only [Set.mem_ofPred_eq]
      rw [rootScan_uses_owner (c tag) n t _ _]
      intro o ho
      rw [hc tag] at ho
      unfold fillRoot
      rw [dite_eq_left ho]
      let left : {i : Root // rootOwner o = i} := ⟨rootOwner o,rfl⟩
      let right : {i : Root // rootOwner o = i} := ⟨tag,ho⟩
      exact congrArg (fun i : {i : Root // rootOwner o = i} => x i.1 ⟨o,i.2⟩)
        (Subtype.ext ho : left = right)
    constructor
    · intro h tag
      by_cases hj : tag ∈ J
      · simpa [K,hj] using (hs tag).mp (h tag hj)
      · simp [K,hj]
    · intro h tag hj
      exact (hs tag).mpr (by simpa [K,hj] using h tag)
  change (Measure.pi (fun _ : Address Root g os L => μ)) E = _
  rw [← (flatten_preserves μ (@rootOwner Root g os L)).measure_preimage hE.nullMeasurableSet,
    hPre, Measure.pi_pi]
  simp only [K, apply_ite, measure_univ]
  rw [← Finset.prod_filter]
  simp


theorem canonical_private_book_product
    [DecidableEq Root] (μ : Measure ℝ) [IsProbabilityMeasure μ] (tags : List Root)
    (focus : Root → Finset (CutEdge g)) (n : ℕ) (t : ℝ) :
    let J := tags.toFinset
    let c : Root → Call Root g os L := fun tag => rootCall tag (focus tag)
    (Measure.pi (fun _ : Address Root g os L => μ))
      {get | ((book (fun o => catalog (nextCall o)) n (rootInput tags focus t)).run get).2 = true} =
      ∏ tag ∈ J, (Measure.pi (fun _ : Address Root g os L => μ)) (rootPass (c tag) n t) := by
  classical
  let c : Root → Call Root g os L := fun tag => rootCall tag (focus tag)
  change _ = ∏ tag ∈ tags.toFinset, (Measure.pi (fun _ : Address Root g os L => μ))
    (rootPass (c tag) n t)
  rw [show {get : Address Root g os L → ℝ |
      ((book (fun o => catalog (nextCall o)) n (rootInput tags focus t)).run get).2 = true} =
      {get | ∀ tag ∈ tags.toFinset, get ∈ rootPass (c tag) n t} by
    ext get
    simp only [Set.mem_ofPred_eq,book_survives_iff,rootInput,List.forall_mem_map,
      List.mem_toFinset,rootPass,c,callScan]]
  rw [root_mass_on_tags μ tags.toFinset c (fun _ => rfl) n t]
  apply Finset.prod_congr rfl
  intro tag _
  have h := root_mass_on_tags μ {tag} c (fun _ => rfl) n t
  simpa using h.symm

end JSP960.BookPrivateCavity

