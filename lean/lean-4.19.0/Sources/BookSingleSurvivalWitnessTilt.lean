module

public import BookSingleSurvivalSelectedChildren
@[expose] public section

/-!
# A stopped path template is a genuine two-block conditioning event

Ignoring root-level competitors leaves just the two first-level blocks
that contain the retained ancestor paths. The full-product unconditional
estimate can therefore be divided by the retention of at most those two
blocks, rather than by the probability of the rare full book.
-/
namespace JSP960.BookSingleSurvival.WitnessTilt
open MeasureTheory Set
open TerminalInvariants RemovalProcess Catalog Eager Replay
open SelectedChildren CompetitionCones CompetitionConditioning OffPathTiming PathProjection
open ConcreteBlocks BlockAssembly ContinuousConditioning
open JSP960.BookPrivateCavity
open scoped ENNReal BigOperators
universe u v
noncomputable section

variable {Root : Type u} [Fintype Root] [DecidableEq Root]
variable {g : Graph} {os : List Offer} {L : Nat}
variable {I : Type v} [Fintype I] [DecidableEq I]
local instance : DecidableEq Offer := Classical.decEq _

abbrev A (Root : Type u) (g : Graph) (os : List Offer) (L : Nat) := Address Root g os L

structure ValidTemplate (Root : Type u) (g : Graph) (os : List Offer) (L : Nat)
    (I : Type v) (a b c : Nat) where
  r : Root
  s : Root
  aPath : List (OfferType os)
  bPath : List (OfferType os)
  focus : Root → Finset (HostEdge g)
  clock : Slots a b c → Address Root g os L
  clockInj : Function.Injective clock
  clockSelected : ∀ i, selected r s aPath bPath (clock i).1.root (word (clock i))
  off : I → Address Root g os L
  offInj : Function.Injective off
  offIsOff : ∀ i, NonrootOff (selected r s aPath bPath) (off i)
  offEncoded : ∀ i, Encoded focus (off i)
  fuel : I → Nat
  cap : ∀ i, (off i).1.history.back.length + fuel i ≤ L
  cut : Triple a b c → I → ℝ
  cutMeas : ∀ i, Measurable fun y => cut y i
  G : Set (Triple a b c)
  GMeas : MeasurableSet G
  GOrders : G ⊆ threeOrders a b c

variable {a b c : Nat}
abbrev Shape := ValidTemplate Root g os L I a b c

def Shape.observe (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c))
    (get : Address Root g os L → ℝ) : Triple a b c :=
  threePick (fun j => get (S.clock j))

def Shape.needs (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    Set (Address Root g os L → ℝ) :=
  {get | S.observe get ∈ S.G ∧ ∀ i, get (S.off i) < S.cut (S.observe get) i →
      rawFailed (S.off i) (S.fuel i) get}

omit [Fintype Root] [DecidableEq Root] [Fintype I] [DecidableEq I] in
theorem Shape.observe_measurable
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    Measurable S.observe := by
  apply (threePick_preserves a b c).measurable.comp
  exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _

omit [DecidableEq Root] [DecidableEq I] in
theorem Shape.needs_measurable
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    MeasurableSet S.needs := by
  have he : S.needs = S.observe ⁻¹' S.G ∩ ⋂ i,
      {get | get (S.off i) < S.cut (S.observe get) i → rawFailed (S.off i) (S.fuel i) get} := by
    ext x
    simp [Shape.needs]
  rw [he]
  refine (S.GMeas.preimage S.observe_measurable).inter (MeasurableSet.iInter fun i => ?_)
  have h1 : MeasurableSet {get : Address Root g os L → ℝ | get (S.off i) < S.cut (S.observe get) i} :=
    measurableSet_lt (measurable_pi_apply _) ((S.cutMeas _).comp S.observe_measurable)
  have h2 : MeasurableSet {get | rawFailed (S.off i) (S.fuel i) get} :=
    rawFailed_measurable _ _ (fun (x : Address Root g os L → ℝ) => x) measurable_pi_apply
  convert h1.compl.union h2 using 1
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
  tauto

def Shape.blockSet
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    Finset (Owner Root os) := by
  classical
  exact {(S.r,S.aPath.head?),(S.s,S.bPath.head?)}

omit [Fintype Root] [Fintype I] [DecidableEq I] in
theorem Shape.blockSet_card
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    S.blockSet.card ≤ 2 := by
  simpa [Shape.blockSet] using Finset.card_insert_le (S.r,S.aPath.head?)
    ({(S.s,S.bPath.head?)} : Finset (Owner Root os))

omit [Fintype Root] [Fintype I] [DecidableEq I] in
theorem Shape.certifies_same_needs
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c))
    (x y : Address Root g os L → ℝ) (ha : ∀ q, firstBlock q ∈ S.blockSet → x q = y q) :
    x ∈ S.needs ↔ y ∈ S.needs := by
  have hs (q : Address Root g os L) (hq : selected S.r S.s S.aPath S.bPath q.1.root (word q) ∨
      ∃ o, NonrootOff (selected S.r S.s S.aPath S.bPath) o ∧ q ∈ Cone o) :
      firstBlock q ∈ S.blockSet := by
    unfold Shape.blockSet
    rcases width_two_witness_support S.r S.s S.aPath S.bPath q hq with h | h <;> simp [h]
  have hObs : S.observe x = S.observe y := by
    unfold Shape.observe
    congr 1
    funext i
    exact ha (S.clock i) (hs _ (Or.inl (S.clockSelected i)))
  have hBranch (i : I) : (∀ q ∈ Cone (S.off i), x q = y q) :=
    fun q hq => ha q (hs q (Or.inr ⟨S.off i,S.offIsOff i,hq⟩))
  change (S.observe x ∈ S.G ∧ ∀ i, x (S.off i) < S.cut (S.observe x) i →
      rawFailed (S.off i) (S.fuel i) x) ↔ _
  rw [hObs]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i hI
    have hEq := branch_congr (S.off i) (S.fuel i) (S.cap i) x y (hBranch i)
    have hRaw := h.2 i (by rwa [hBranch i _ (self_cone _)])
    unfold rawFailed at hRaw ⊢
    rwa [← hEq]
  · intro h
    refine ⟨h.1,?_⟩
    intro i hI
    have hEq := branch_congr (S.off i) (S.fuel i) (S.cap i) x y (hBranch i)
    have hRaw := h.2 i (by rwa [← hBranch i _ (self_cone _)])
    unfold rawFailed at hRaw ⊢
    rwa [hEq]

def Shape.fillBlockSubset
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c))
    (x : ∀ i : {i // i ∈ S.blockSet}, TapeAt (g:=g) (L:=L) i.1)
    (q : Address Root g os L) : ℝ :=
  if h : firstBlock q ∈ S.blockSet then x ⟨firstBlock q,h⟩ ⟨q,rfl⟩ else 0

omit [Fintype Root] [Fintype I] [DecidableEq I] in
theorem Shape.fillBlockSubset_measurable
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    Measurable S.fillBlockSubset := by
  apply measurable_pi_iff.mpr
  intro q
  unfold Shape.fillBlockSubset
  split
  · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact measurable_const

def Shape.conditioningWitness
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    PairWitness (X:=TapeAt (Root:=Root) (g:=g) (os:=os) (L:=L)) where
  support := S.blockSet
  localEvent := S.fillBlockSubset ⁻¹' S.needs
  measurable := S.needs_measurable.preimage S.fillBlockSubset_measurable

omit [DecidableEq I] in
theorem Shape.witness_eq
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c)) :
    S.conditioningWitness.event = (flatten firstBlock) ⁻¹' S.needs := by
  ext x
  change S.fillBlockSubset (select (· ∈ S.blockSet) x) ∈ S.needs ↔ flatten firstBlock x ∈ S.needs
  apply S.certifies_same_needs
  intro q hq
  simp [Shape.fillBlockSubset,select,flatten,hq]

/-- External cavity calibration may be fed here as a pointwise product
envelope for the prepared witness, independently of any realization of
the selected clocks. -/
def Shape.Calibrated
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c))
    (D : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ y ∈ S.G,
    (∏ i, (Measure.pi (fun _ : {q // assignCone S.off q = some i} => clockMeasure))
       (allowedCompetitor S.off i S.fuel (S.cut y))) ≤ K * threeWeight D y

def timingBound (D : ℝ) (K : ℝ≥0∞) (a b c : Nat) : ℝ≥0∞ :=
  K * (ENNReal.ofReal (WitnessMass.timeBudget D))^(a+b+c) *
    ((a.factorial : ℝ≥0∞)⁻¹ * (b.factorial : ℝ≥0∞)⁻¹ * (c.factorial : ℝ≥0∞)⁻¹)

omit [DecidableEq Root] in
theorem Shape.unconditional_mass_le
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c))
    {D : ℝ} (hD : 0 < D) (K : ℝ≥0∞) (hc : S.Calibrated D K) :
    (Measure.pi (fun _ : Address Root g os L => clockMeasure)) S.needs ≤ timingBound D K a b c := by
  have hClosed := selected_prefix_closed S.r S.s S.aPath S.bPath
  have hOff i j (hne : i ≠ j) : Disjoint (Cone (S.off i)) (Cone (S.off j)) :=
    distinct_off_cones _ hClosed S.focus (S.offIsOff i).off (S.offIsOff j).off
      (S.offEncoded i) (S.offEncoded j) (fun h => hne (S.offInj h))
  have hOutside (j : Slots a b c) (i : I) : S.clock j ∉ Cone (S.off i) :=
    off_disjoint_from_selected _ hClosed (S.offIsOff i).off (S.clockSelected j)
  let cutOuter := fun (x : Other S.off) i => S.cut (threePick (fun j =>
    x ⟨S.clock j,assign_none_of_outside S.off (S.clock j) (hOutside j)⟩)) i
  have hCutOuter i : Measurable fun x => cutOuter x i := by
    apply (S.cutMeas i).comp
    apply (threePick_preserves a b c).measurable.comp
    exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact actual_likelihood_bound a b c S.off hOff S.clock S.clockInj hOutside
    S.fuel S.cap cutOuter hCutOuter S.G S.GMeas S.GOrders hD K (fun _ hx => hc _ hx)

/-- A selected template's bound costs only the two local keep
probabilities, no matter how unlikely the full book is. -/
theorem Shape.conditioned_mass_le
    (S : Shape (Root:=Root) (g:=g) (os:=os) (L:=L) (I:=I) (a:=a) (b:=b) (c:=c))
    {D : ℝ} (hD : 0 < D) (K : ℝ≥0∞) (hc : S.Calibrated D K)
    (ret : ∀ i : Owner Root os, Set (TapeAt (g:=g) (L:=L) i))
    (hp : ∀ i, (Measure.pi (fun _ : {o : Address Root g os L // firstBlock o = i} => clockMeasure))
      (ret i) ≠ 0)
    (b₀ : ℝ≥0∞) (hb₀ : b₀ ≤ 1)
    (hret : ∀ i ∈ S.blockSet, b₀ ≤ (Measure.pi
      (fun _ : {o : Address Root g os L // firstBlock o = i} => clockMeasure)) (ret i)) :
    afterAll (fun i => Measure.pi (fun _ : {o : Address Root g os L // firstBlock o = i} => clockMeasure))
      ret S.conditioningWitness.event ≤ timingBound D K a b c / b₀^2 := by
  have hstep := afterAll_two_blocks_le
    (fun i : Owner Root os => Measure.pi (fun _ : {o : Address Root g os L // firstBlock o = i} => clockMeasure))
    ret hp S.blockSet S.blockSet_card S.conditioningWitness.localEvent
    S.conditioningWitness.measurable b₀ hb₀ hret
  change _ ≤ (Measure.pi (fun i : Owner Root os =>
    Measure.pi (fun _ : {o : Address Root g os L // firstBlock o = i} => clockMeasure)))
    S.conditioningWitness.event / b₀^2 at hstep
  apply hstep.trans
  rw [S.witness_eq,(flatten_preserves clockMeasure firstBlock).measure_preimage S.needs_measurable.nullMeasurableSet]
  exact ENNReal.div_le_div_right (S.unconditional_mass_le hD K hc) _

end
end JSP960.BookSingleSurvival.WitnessTilt
