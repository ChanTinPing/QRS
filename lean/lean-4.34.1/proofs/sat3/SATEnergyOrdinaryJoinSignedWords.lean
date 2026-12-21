module

public import SATEnergyOrdinarySignedCutoff
@[expose] public section

/-! Tag and concatenate the two actual variable arms. The sign component is
retained by every coordinatewise read, and its census is exactly arm degree. -/

noncomputable section
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {Y Z : Type}

/-- Negative slots stay in the first block and positive slots in the second. -/
def joinSignedWords (left right : CountedReport Y) : CountedReport (Bool × Y) :=
  ⟨left.1 + right.1, Fin.addCases (fun i => (false,left.2 i)) (fun j => (true,right.2 j))⟩

theorem signedProfile_join (left right : CountedReport Y) (b : Bool) :
    signedProfile Prod.fst (joinSignedWords left right) b =
      if b then right.1 else left.1 := by
  let g : Fin (left.1 + right.1) → Bool × Y :=
    Fin.addCases (fun i => (false,left.2 i)) (fun j => (true,right.2 j))
  have h : signedProfile Prod.fst (joinSignedWords left right) b =
      ∑ i : Fin (left.1 + right.1), if (g i).1 = b then (1 : ℕ) else 0 := by
    change #((univ : Finset (Fin (left.1 + right.1))).filter (fun i => (g i).1 = b)) = _
    rw [← sum_filter]
    simp
  rw [h, Fin.sum_univ_add]
  cases b <;> simp [g, Fin.addCases_right]

theorem rawRead_joinSignedWords (f : Y → Z) (left right : CountedReport Y) :
    rawRead (Prod.map id f) (joinSignedWords left right) =
      joinSignedWords (rawRead f left) (rawRead f right) := by
  unfold rawRead joinSignedWords
  congr 1
  funext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;> simp [Fin.addCases_right]

variable [MeasurableSpace Y]

private def paddedRead [Nonempty Y] (m : ℕ) (i : Fin m) (w : CountedReport Y) : Y :=
  if h : w.1 = m then w.2 (Fin.cast h.symm i) else Classical.choice inferInstance

private theorem paddedRead_measurable [Nonempty Y] (m : ℕ) (i : Fin m) :
    Measurable (paddedRead (Y := Y) m i) := by
  apply measurable_of_sigma_components
  intro j
  by_cases hj : j = m
  · subst j
    simpa [paddedRead] using (measurable_pi_apply i : Measurable (fun f : Fin m → Y => f i))
  · simp [paddedRead,hj,measurable_const]

theorem joinSignedWords_measurable [Nonempty Y] :
    Measurable (fun p : CountedReport Y × CountedReport Y => joinSignedWords p.1 p.2) := by
  let atDegree (t : ℕ × ℕ) (p : CountedReport Y × CountedReport Y) :
      CountedReport (Bool × Y) :=
    ⟨t.1+t.2, Fin.addCases
      (fun i => (false,paddedRead t.1 i p.1))
      (fun j => (true,paddedRead t.2 j p.2))⟩
  have hat (t : ℕ × ℕ) : Measurable (atDegree t) := by
    apply (measurable_sigma_mk_of (t.1+t.2)).comp
    apply Measurable.of_eval
    intro a
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · simpa only [Fin.addCases_left] using
        (measurable_const.prodMk ((paddedRead_measurable (Y:=Y) t.1 i).comp measurable_fst)
           : Measurable (fun p : CountedReport Y × CountedReport Y =>
              (false,paddedRead t.1 i p.1)))
    · simpa only [Fin.addCases_right] using
        (measurable_const.prodMk ((paddedRead_measurable (Y:=Y) t.2 j).comp measurable_snd)
           : Measurable (fun p : CountedReport Y × CountedReport Y =>
              (true,paddedRead t.2 j p.2)))
  have hdegree : Measurable (fun w : CountedReport Y => w.1) :=
    measurable_of_sigma_components (fun _ => measurable_const)
  have hpair : Measurable (fun p : CountedReport Y × CountedReport Y => (p.1.1,p.2.1)) :=
    (hdegree.comp measurable_fst).prodMk (hdegree.comp measurable_snd)
  have hfits (p : CountedReport Y × CountedReport Y) :
      atDegree (p.1.1,p.2.1) p = joinSignedWords p.1 p.2 := by
    rcases p with ⟨⟨a,al⟩,⟨b,br⟩⟩
    simp [atDegree,joinSignedWords,paddedRead]
  intro S hS
  have hpre :
      (fun p : CountedReport Y × CountedReport Y => joinSignedWords p.1 p.2) ⁻¹' S =
        ⋃ t : ℕ × ℕ, ({p | (p.1.1,p.2.1) = t} ∩ (atDegree t) ⁻¹' S) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨(p.1.1,p.2.1),rfl,by simpa only [hfits p] using hp⟩
    · rintro ⟨t,ht,hs⟩
      subst t
      exact hfits p ▸ hs
  rw [hpre]
  apply MeasurableSet.iUnion
  intro t
  exact ((measurableSet_singleton t).preimage hpair).inter (hS.preimage (hat t))


/-- The word law of an actual finite marked star: the payload may depend on both
arms, provided the occurrence lists themselves are not changed. -/
def wholeStarMarkedLaw
    (F : WholeStar → CountedReport Y × CountedReport Y) : Measure (CountedReport (Bool × Y)) :=
  Measure.map (fun w => joinSignedWords (F w).1 (F w).2) wholeStarLaw

/-- Variable report marks may inspect the rest of the star. The true signed
reference depends only on the two preserved arm lengths, not on the marks. -/
theorem marked_wholeStar_signed_reference [Nonempty Y] [Countable Y]
    [MeasurableSingletonClass Y] {F : WholeStar → CountedReport Y × CountedReport Y}
    (hF : Measurable F) (hL : ∀ p, (F p).1.1 = p.1.1)
    (hR : ∀ p, (F p).2.1 = p.2.1) (k : Bool → ℕ) :
    (wholeStarMarkedLaw F {w | signedProfile Prod.fst w = k}).toReal =
      poissonWeight Boundary.rate (k false) * poissonWeight Boundary.rate (k true) := by
  let _ : MeasurableSingletonClass (CountedReport (Bool × Y)) := countedReport_singleton
  have hS : MeasurableSet {w : CountedReport (Bool × Y) | signedProfile Prod.fst w = k} :=
    (Set.to_countable _).measurableSet
  let J := fun w : WholeStar => joinSignedWords (F w).1 (F w).2
  have hJ : Measurable J := joinSignedWords_measurable.comp hF
  change ((Measure.map J wholeStarLaw) {w | signedProfile Prod.fst w = k}).toReal = _
  rw [Measure.map_apply hJ hS]
  have hE : J ⁻¹' {w | signedProfile Prod.fst w = k} =
      {p : WholeStar | p.1.1 = k false ∧ p.2.1 = k true} := by
    ext p
    change signedProfile Prod.fst (J p) = k ↔ _
    constructor
    · intro h
      exact ⟨by simpa [J, signedProfile_join, hL] using congrFun h false,
        by simpa [J, signedProfile_join, hR] using congrFun h true⟩
    · rintro ⟨ha,hb⟩
      funext v
      cases v <;> simp [J,signedProfile_join,hL,hR,ha,hb]
  rw [hE]
  exact wholeStar_signed_degree_mass k


/-- The marker itself may be random. Its joint law need only project onto the
actual bare star law, and each output arm must keep its genuine length. -/
theorem rooted_marked_wholeStar_signed_reference {Q : Type} [MeasurableSpace Q]
    [Nonempty Y] [Countable Y] [MeasurableSingletonClass Y]
    (μ : Measure Q) {p : Q → WholeStar} (hp : Measurable p)
    (hbare : Measure.map p μ = wholeStarLaw)
    {F : Q → CountedReport Y × CountedReport Y}
    (hF : Measurable F) (hL : ∀ z, (F z).1.1 = (p z).1.1)
    (hR : ∀ z, (F z).2.1 = (p z).2.1) (k : Bool → ℕ) :
    (Measure.map (fun w => joinSignedWords (F w).1 (F w).2) μ
      {w | signedProfile Prod.fst w = k}).toReal =
      poissonWeight Boundary.rate (k false) * poissonWeight Boundary.rate (k true) := by
  let _ : MeasurableSingletonClass (CountedReport (Bool × Y)) := countedReport_singleton
  have hS : MeasurableSet {w : CountedReport (Bool × Y) | signedProfile Prod.fst w = k} :=
    (Set.to_countable _).measurableSet
  let J := fun w : Q => joinSignedWords (F w).1 (F w).2
  have hJ : Measurable J := joinSignedWords_measurable.comp hF
  let E := {w : WholeStar | w.1.1 = k false ∧ w.2.1 = k true}
  have hE : MeasurableSet E :=
    ((degree_atom_measurable (k false)).preimage measurable_fst).inter
      ((degree_atom_measurable (k true)).preimage measurable_snd)
  have hEq : J ⁻¹' {w | signedProfile Prod.fst w = k} = p ⁻¹' E := by
    ext z
    change signedProfile Prod.fst (J z) = k ↔ (p z).1.1 = k false ∧ (p z).2.1 = k true
    constructor
    · intro h
      exact ⟨by simpa [J, signedProfile_join, hL] using congrFun h false,
        by simpa [J, signedProfile_join, hR] using congrFun h true⟩
    · rintro ⟨ha,hb⟩
      funext v
      cases v <;> simp [J,signedProfile_join,hL,hR,ha,hb]
  change ((Measure.map J μ) {w | signedProfile Prod.fst w = k}).toReal = _
  rw [Measure.map_apply hJ hS, hEq, ← Measure.map_apply hp hE, hbare]
  exact wholeStar_signed_degree_mass k

/-- Reading any finite-resolution payload before adding the sign tags leaves the
whole-star signed-count law exactly the original two Poisson factors. -/
theorem projected_wholeStar_signed_reference [Nonempty Y] [Countable Y]
    [MeasurableSingletonClass Y] {f : WholeClauseHalf → Y} (hf : Measurable f) (k : Bool → ℕ) :
    (Measure.map (fun w : WholeStar => joinSignedWords (rawRead f w.1) (rawRead f w.2))
      wholeStarLaw {w | signedProfile Prod.fst w = k}).toReal =
      poissonWeight Boundary.rate (k false) * poissonWeight Boundary.rate (k true) := by
  let _ : MeasurableSingletonClass (CountedReport (Bool × Y)) := countedReport_singleton
  have hS : MeasurableSet {w : CountedReport (Bool × Y) | signedProfile Prod.fst w = k} :=
    (Set.to_countable _).measurableSet
  let J := fun w : WholeStar => joinSignedWords (rawRead f w.1) (rawRead f w.2)
  have hJ : Measurable J := joinSignedWords_measurable.comp
    (((rawRead_meas hf).comp measurable_fst).prodMk ((rawRead_meas hf).comp measurable_snd))
  change ((Measure.map J wholeStarLaw) {w | signedProfile Prod.fst w = k}).toReal = _
  rw [Measure.map_apply hJ hS]
  have hE : J ⁻¹' {w | signedProfile Prod.fst w = k} =
      {p : WholeStar | p.1.1 = k false ∧ p.2.1 = k true} := by
    ext p
    change signedProfile Prod.fst (J p) = k ↔ _
    constructor
    · intro h
      exact ⟨by simpa [J, signedProfile_join, rawRead] using congrFun h false,
        by simpa [J, signedProfile_join, rawRead] using congrFun h true⟩
    · rintro ⟨ha,hb⟩
      funext v
      cases v <;> simp [J, signedProfile_join, rawRead, ha, hb]
  rw [hE]
  exact wholeStar_signed_degree_mass k

end Response.SATModel.CensusReturn
#print axioms Response.SATModel.CensusReturn.signedProfile_join
#print axioms Response.SATModel.CensusReturn.joinSignedWords_measurable

#print axioms Response.SATModel.CensusReturn.projected_wholeStar_signed_reference

#print axioms Response.SATModel.CensusReturn.marked_wholeStar_signed_reference

#print axioms Response.SATModel.CensusReturn.rooted_marked_wholeStar_signed_reference
