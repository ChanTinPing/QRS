module

public import BookPrivateCavitySameMStaticPositiveT4Clock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.BookSingleSurvival
open Catalog Eager Replay Visits PathLayout SeedOrigin Chronological CanonicalDefect ActualSpines
open CodeEvent ShortCodeHit HostFreeShape ConcreteBlocks FirstKeep BlockAssembly FixedGate
open PriorCompetition PairScore ContinuousConditioning PreparedCalibration SeedAndAncestors LiveLong
open OffPathEnvelope WitnessMass
open scoped List ENNReal BigOperators
universe u
noncomputable section
variable {Root : Type u} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1200000 in
theorem degree_late_pointwise_witness_score [Nontrivial Root] {v₀ : ℕ}
    (tags : List Root)
    (focus : Root→Finset (HostEdge g)) (f : Root→Edge)
    (hF : ∀ r,physicalFocus (focus r)={f r}) (hf : Function.Injective f)
    (fuel d n B : ℕ) (hCap : fuel≤L+1) (hd : d≤L+1) (t : ℝ) {D : ℝ} (hD : 0<D)
    (seed : Finset Edge) (U : Finset Nat) (labels : Fin v₀→Nat)
    (hSeed : seed⊆g.toFinset) (hCan : ∀ e∈seed,e.1<e.2)
    (hKnown : ∀ e∈seed,e.1∈U ∧ e.2∈U) (hFree : ∀ T : Offer,¬faceEdges T⊆seed)
    (hFIn : ∀ r,f r∈seed) (hU : U=Finset.univ.image labels)
    (hVert : ∀ T∈os,∀ x∈faceVerts T,x<n)
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (hB : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (hCal : ∀ X : Layout Root os L,
      (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
      ∀ get : Address Root g os L→ℝ,
      pathConditions get fuel (rootCall X.r (focus X.r)) t (X.stem++X.left) →
      pathConditions get fuel (rootCall X.s (focus X.s)) t (X.stem++X.right) →
      SiteCalibrated X focus D fuel) :
    let W := book (fun (o : Address Root g os L)=>Catalog.catalog (nextCall o)) fuel (rootInput tags focus t)
    ((Measure.pi (fun _ : Address Root g os L=>clockMeasure))
      {get | ¬NoConflict (fun o=>o.2) (W.run get).1}).toReal ≤
      ∑ r : Root,∑ s : Root,
        (2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)
          +(if seedExtra g seed U then 1 else 0)+t4ShortScore f seed labels r s d n D g) := by
  classical
  let W := book (fun (o : Address Root g os L)=>Catalog.catalog (nextCall o)) fuel (rootInput tags focus t)
  let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
  let ν := Measure.pi (fun i : Owner Root os=>law (g:=g) (L:=L) i)
  let Bad : Set (Address Root g os L→ℝ) := {get | ¬NoConflict (fun o=>o.2) (W.run get).1}
  have hMeas : MeasurableSet Bad := Observable.book_run_event_measurable
    (fun (o : Address Root g os L)=>Catalog.catalog (nextCall o)) fuel (rootInput tags focus t) id
    (fun o=>measurable_pi_apply o) (fun a=>¬NoConflict (fun o : Address Root g os L=>o.2) a.1)
  have hμ : μ Bad=ν (flatten firstBlock ⁻¹' Bad) :=
    ((flatten_preserves clockMeasure firstBlock).measure_preimage hMeas.nullMeasurableSet).symm
  have hUnit : ∀ᵐ x ∂ν, x∈LongBin.unitTapes := by
    have h := LongBin.unit_conull_afterAll (blockKeep (L:=L) (os:=os) [] focus fuel t)
    rwa [t4_afterAll_nil] at h
  have hR (r : Root) : Regular (physicalCall (rootCall (L:=L) (os:=os) r (focus r))) :=
    Or.inl ⟨rfl,by change (physicalFocus (focus r)).card=1; rw [hF,Finset.card_singleton]⟩
  let De (r : Root) := LongBin.deepUnrestricted (os:=os) (L:=L) r focus fuel t d
  let Ex : Set (∀ i : Owner Root os,TapeAt (g:=g) (L:=L) i) := if seedExtra g seed U then univ else ∅
  let E (r s : Root) (a b c : Fin d) (code : Code n v₀ a.1 b.1 c.1) :=
    guardedEvent (os:=os) code (fun i=>{f (t4IndexPair r s i)}) seed labels (t4IndexPair r s)
      focus fuel d hCap t
  let Codes (r s : Root) := ⋃ a,⋃ b,⋃ c,⋃ code,E r s a b c code
  let Bins (r s : Root) := ((De r ∪ De s) ∪ Ex) ∪ Codes r s
  have hSub : flatten firstBlock ⁻¹' Bad ∩ LongBin.unitTapes ⊆ ⋃ r,⋃ s,Bins r s := by
    intro x hx
    have hx' : ¬NoConflict (fun o : Address Root g os L=>o.2.1) (W.run (flatten firstBlock x)).1 := by
      intro h
      apply hx.1
      intro o ho p hp he
      exact h o ho p hp (congrArg Subtype.val he)
    obtain ⟨r,s,hne,hBad⟩ : ∃ r s : Root,r≠s ∧
        ¬NoConflict (fun o : Address Root g os L=>o.2.1)
          (words (trace (rootCall r (focus r)) (rootCall s (focus s)) fuel t t
            (flatten firstBlock x))) := by
      obtain ⟨r,_,s,_,hPair⟩ := RareCover.book_conflict_root_subset tags focus t fuel (flatten firstBlock x) hx'
      rcases hPair with ⟨rfl,hSingle⟩|⟨hne,hBad⟩
      · obtain ⟨s,hs⟩ := exists_ne r
        refine ⟨r,s,hs.symm,?_⟩
        intro h
        apply hSingle
        intro x hx y hy he
        exact h x (by change x∈words (_++_); rw [words_append]; exact List.mem_append_left _ hx)
          y (by change y∈words (_++_); rw [words_append]; exact List.mem_append_left _ hy) he
      · exact ⟨r,s,hne,hBad⟩
    have hCover := t4_general_seed_pair_cover (fun T hT=>hw T (List.mem_toFinset.mpr hT))
      focus f hF hf r s hne fuel d hCap t x hx.2 seed U hSeed hCan hKnown hFree
        (hFIn r) (hFIn s) labels hU hVert hBad
    refine Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨s,?_⟩⟩
    rcases hCover with h|h|h|⟨a,b,c,code,hh⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · have hh : seedExtra g seed U := h
      exact Or.inl (Or.inr (by simp only [Ex,ite_eq_left hh,Set.mem_univ]))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,
        Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨code,hh⟩⟩⟩⟩)
  have hM (r s : Root) : (ν (Codes r s)).toReal ≤ t4ShortScore f seed labels r s d n D g := by
    apply (real_measure_iUnion_le ν _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (real_measure_iUnion_le ν _).trans
    apply Finset.sum_le_sum
    intro b _
    apply (real_measure_iUnion_le ν _).trans
    apply Finset.sum_le_sum
    intro c _
    apply (real_measure_iUnion_le ν _).trans
    apply Finset.sum_le_sum
    intro code _
    apply t4_pointwise_short_clock _ _ _ _ _ _ _ _ _ _ hD (fun T hT=>hw T (List.mem_toFinset.mpr hT))
      (fun i=>hR (t4IndexPair r s i))
    intro X _ h
    obtain ⟨hl,hr,get,hL,hRR⟩ := h
    exact hCal X hl.le hr.le get hL hRR
  change (μ Bad).toReal ≤ _
  rw [hμ,←measure_inter_conull hUnit]
  apply (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hSub)).trans
  apply (real_measure_iUnion_le ν _).trans
  apply Finset.sum_le_sum
  intro r _
  apply (real_measure_iUnion_le ν _).trans
  apply Finset.sum_le_sum
  intro s _
  have hEx : (ν Ex).toReal = (if seedExtra g seed U then 1 else 0) := by
    by_cases h : seedExtra g seed U <;> simp [Ex,h,ν]
  have hBin : (ν (Bins r s)).toReal ≤ ((ν (De r)).toReal + (ν (De s)).toReal +
      (ν Ex).toReal) + (ν (Codes r s)).toReal :=
    (real_measure_union_le ν ((De r ∪ De s) ∪ Ex) (Codes r s)).trans
      (add_le_add ((real_measure_union_le ν (De r ∪ De s) Ex).trans
        (add_le_add (real_measure_union_le ν (De r) (De s)) le_rfl)) le_rfl)
  refine hBin.trans ?_
  rw [hEx,two_mul]
  exact add_le_add (add_le_add (add_le_add
    (t4_pointwise_deep_clock r focus fuel d hCap hd t hD hw (hR r) B hB hCal)
    (t4_pointwise_deep_clock s focus fuel d hCap hd t hD hw (hR s) B hB hCal)) le_rfl) (hM r s)

end
end JSP960.BookPrivateCavity.SameM

