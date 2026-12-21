module

public import TrueFourCycleNativeLateOldNamedFixedProgramme
public import TrueFourCycleNativeLateOldNamedCanonicalReset
public import TrueFourCycleNativeLateDecodedRosterDensity
@[expose] public section

/-! The old named section of a fixed long chart. A row is
indexed by its paid clock, not by its caller or its logical
address. Decode the predecessor and the pair from that clock
and the prescribed phase. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B B' L : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

def namedConeHostPort (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (live : ∀ b i,coneIncomingCharge v vs b i⊆g.toFinset) (b : Bool) (i : Fin L) :
    Finset (HostEdge g) :=
  {canonicalConePaidTag v vs b i (live b i) true,
   canonicalConePaidTag v vs b i (live b i) false}

theorem named_cone_host_ports_live
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ}) :
    ∀ b i,coneIncomingCharge v vs b i⊆g.toFinset := by
  intro b i e he
  exact List.mem_toFinset.mpr ((eligible_iff_edges.mp
    (hinit (τ i).val (List.mem_toFinset.mp (τ i).property))) e
    (mem_faceEdges.mp (coneIncomingCharge_subset_gate v vs hv b (τ i).val i (hτ i) he)))

def decodedNamedOldConeReset
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (live : ∀ b i,coneIncomingCharge v vs b i⊆g.toFinset)
    (assayBan : Finset Offer) (b : Bool) (j : Fin L) :
    Call Unit g (trimOffers os assayBan) B' :=
  rootCall () ((decodedOldConeParent b j).elim ∅ (namedConeHostPort v vs live b))

theorem actual_old_named_chart_decodes_reset_and_price
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (live : ∀ b i,coneIncomingCharge v vs b i⊆g.toFinset)
    (assayBan : Finset Offer) (b : Bool) (i j : Fin L)
    (hPred : decodedOldConeParent b j=some i) (hGone : (τ i).val∈assayBan)
    (c : Call Root g os B) (hParent : (physicalCall c).parent=some (τ i).val)
    (hFocus : (physicalCall c).focus=coneIncomingCharge v vs b i)
    (q : ℕ) (κ : ℝ)
    (hPrice : ∀ e f : HostEdge g,e≠f→∀ p : Offer,p∉(trimOffers os assayBan).toFinset→
      e.val∈faceEdges p→f.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os assayBan) (L:=B') () {e,f}) q s≤
        (4:ℝ≥0∞)*weightENN κ s) :
    let d := decodedNamedOldConeReset (os:=os) (B':=B') v vs live assayBan b j
    trimPhysicalReset assayBan B' c=d ∧
      ∀ s∈Icc (0:ℝ) 1,callMass d q s≤(4:ℝ≥0∞)*weightENN κ s := by
  intro d
  obtain ⟨hne,hreset,hgone,he,hf⟩ := paid_named_old_reset_is_the_fixed_canonical_pair
    (B':=B') v vs hv b i (τ i) (hτ i) assayBan hGone c hParent hFocus (live b i)
  have hd : d=rootCall () (namedConeHostPort v vs live b i) := by
    unfold d decodedNamedOldConeReset
    rw [hPred]
    rfl
  rw [hd]
  exact ⟨hreset,hPrice _ _ hne (τ i).val hgone he hf⟩

/-- Canonical old marks lift to their original caller indices
only for the proof. The chart keeps the mark, its phase, and
a deterministic reset; no inverse permutation is enumerated. -/
def paidNamedClockReindex (S : Finset (Fin L)) (mark : S→Fin L)
    (hinj : Function.Injective mark) : S ≃ (Finset.univ.image mark : Finset (Fin L)) :=
  Equiv.ofBijective (fun i=>⟨mark i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h=>hinj (congrArg Subtype.val h),by
      intro j
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp j.property
      exact ⟨i,Subtype.ext he⟩⟩

theorem paid_named_clock_reindex_val (S : Finset (Fin L)) (mark : S→Fin L)
    (hinj : Function.Injective mark) (j : (Finset.univ.image mark : Finset (Fin L))) :
    mark ((paidNamedClockReindex S mark hinj).symm j)=j.val :=
  congrArg Subtype.val ((paidNamedClockReindex S mark hinj).apply_symm_apply j)

end
end JSP960.TrueFourCycle

