module

public import SATEnergyFixedWindowBridge
@[expose] public section

/-! The source table is an exact integer census, not a publicly
observable list of its hidden colours. Its repeated inventory and every
signed degree comparison are unchanged if one replaces the sampler. No
claim of equal graph, repair, or price laws is made by this replacement. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 120000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary

structure Frame (Y : Type) where
  V : Type
  [fin : Fintype V]
  u : ℕ
  [pos : NeZero u]
  deg : V → ℕ
  l : Ports u → Bool × Y
  r : OrderedVariablePorts deg → Bool × Y
  matchCount : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a}
  fit : (Fintype.card V : ℝ) * density ≤ u
attribute [instance] Frame.fin Frame.pos

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)

abbrev colours := LiveMacroColour (s.l ∘ finProdFinEquiv.symm)
instance inhabitedColours : Nonempty s.colours :=
  ⟨liveMacroColour (s.l ∘ finProdFinEquiv.symm) ⟨0,Nat.mul_pos (NeZero.pos s.u) (by decide)⟩⟩

def names := inventoryOfBalancedWords s.deg s.l s.r Prod.fst s.matchCount

def sampled {X D : Type} [Fintype X] [Fintype D]
    (g : Garden s.colours X D (s.u*3)) : PaperFactory density :=
  repeatedWordFactory density_pos g s.names s.fit

def reference := paperFactoryOfBalancedWords s.deg density_pos s.l s.r Prod.fst s.matchCount s.fit

omit [Fintype Y] in
theorem short {X D : Type} [Fintype X] [Fintype D]
    (g : Garden s.colours X D (s.u*3)) (t : ℕ) (a : Shape) :
    (s.sampled g).short t a = s.reference.short t a := by
  unfold PaperFactory.short
  change Probe.avg ((s.sampled g).tags t) (fun _ =>
    shortShape density (repeatedInventory (repeat_fits_population density_pos
      (Fintype.card s.V) s.u t s.fit) s.names) a) =
    Probe.avg (s.reference.tags t) (fun _ =>
    shortShape density (repeatedInventory (repeat_fits_population density_pos
      (Fintype.card s.V) s.u t s.fit) s.names) a)
  rw [Probe.avg_const,Probe.avg_const]

end Frame

def tableFrame {Y C V : Type} [Fintype Y] [Fintype C] [Fintype V]
    (nc : C → ℕ) (c : C → CountedReport (Bool × Y)) (h3 : ∀ t, (c t).1 = 3)
    (nv : V → ℕ) (v : V → CountedReport (Bool × Y)) [NeZero (integerMacroCount nc)]
    (S : Finset (VariableRows nv)) (hIso : ∀ x ∈ S, varRowDegree nv v x = 0)
    (hBal : ∀ a, (∑ t, nc t * finitePortCount (c t) a) = ∑ t, nv t * finitePortCount (v t) a)
    (hfit : (Nat.card (RetainedRows S) : ℝ) * density ≤ integerMacroCount nc) : Frame Y where
  V := RetainedRows S
  u := integerMacroCount nc
  deg := retainedDegree S (varRowDegree nv v)
  l := clauseTableColour nc c h3
  r := retainedTableColour nv v S
  matchCount := fittedWordColours_balance nc c h3 nv v S hIso hBal
  fit := by rwa [← Nat.card_eq_fintype_card]

theorem table_reference {Y C V : Type} [Fintype Y] [Fintype C] [Fintype V]
    (nc : C → ℕ) (c : C → CountedReport (Bool × Y)) (h3 : ∀ t, (c t).1 = 3)
    (nv : V → ℕ) (v : V → CountedReport (Bool × Y)) [NeZero (integerMacroCount nc)]
    (S : Finset (VariableRows nv)) (hIso : ∀ x ∈ S, varRowDegree nv v x = 0)
    (hBal : ∀ a, (∑ t, nc t * finitePortCount (c t) a) = ∑ t, nv t * finitePortCount (v t) a)
    (hfit : (Nat.card (RetainedRows S) : ℝ) * density ≤ integerMacroCount nc) :
    (tableFrame nc c h3 nv v S hIso hBal hfit).reference =
      fittedPaperFactoryOfIntegerWords nc c h3 nv v density_pos S hIso hBal hfit Prod.fst := rfl

def fittedFrame (d D N : ℕ) {Y : Type} [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) [NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ)))]
    (hs : ActualProfileSlack d D N φ) : Frame Y := by
  let v := fun w : actualVarWordType Y D => w.val
  let c := @exactClauseWord (Bool × Y)
  let pv := actualVarWordRates d D φ
  let pc := actualClWordRates d φ
  let C := positiveRoundedVariableCount N v c pv pc
  let deg := varRowDegree C (appendedSingletonRows v)
  let p := Fintype.card (VariableRows C)
  let u := integerMacroCount (typedCeil N pc)
  let P := exists_fitted_isolate_deletion deg u density hs
  let S := Classical.choose P
  have hS : (∀ x ∈ S, deg x = 0) ∧ Nat.card (RetainedRows S) = fittingPopulation density p u :=
    Classical.choose_spec P
  have hfit : (Nat.card (RetainedRows S) : ℝ) * density ≤ u := by
    rw [hS.2]
    exact fittingPopulation_fitted density_pos p u
  have hb := roundedWordRates_balance N v c pv pc (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (actualFiniteProjectedRates_balance d D hφ)
  exact tableFrame (typedCeil N pc) c (fun t => t.property)
    C (appendedSingletonRows v) S hS.1 hb hfit

set_option maxHeartbeats 170000 in
theorem fittedFrame_reference (d D N : ℕ) {Y : Type} [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) [NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ)))]
    (hs : ActualProfileSlack d D N φ) :
    (fittedFrame d D N hφ hs).reference = fittedPaperFactoryOfActualProjection d D N hφ hs := by
  dsimp only [fittedFrame, fittedPaperFactoryOfActualProjection, fittedPaperFactoryOfRoundedWords]
  apply table_reference

#print axioms Frame.short
#print axioms fittedFrame_reference
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Sampler replacement for the joint window argument. The offers must
be proved for the *new* sampler. Only the private table of named owners,
the public shortage and the decoded integer target are inherited. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 100000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary
attribute [local instance] listSpace listSingle

structure Draw {Y : Type} [Fintype Y] (s : Frame Y) where
  Tape : Type
  [fin : Fintype Tape]
  garden : Garden s.colours Tape PUnit (s.u*3)
attribute [instance] Draw.fin

abbrev Choose := ∀ m : ℕ, (s : Frame (Payload m)) → Draw s

namespace Redraw
variable (choose : Choose)
def factory (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ) (m D N : ℕ)
    [NeZero (MacroN d e m N)] (hs : ActualProfileSlack d D N (keepReport d e m)) :=
  let s := fittedFrame d D N (keep_meas d e m) hs
  s.sampled (choose m s).garden

theorem shortage (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ) (m D N : ℕ)
    [NeZero (MacroN d e m N)] (hs : ActualProfileSlack d D N (keepReport d e m))
    (t : ℕ) (a : Shape) :
    (factory choose d e m D N hs).short t a = (WindowTrace.factory d e m D N hs).short t a := by
  unfold factory WindowTrace.factory
  rw [← fittedFrame_reference]
  exact Frame.short _ (choose m (fittedFrame d D N (keep_meas d e m) hs)).garden t a

def PriceOffer : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ e : LiteralEdgeReport d ↪ ℕ,
  ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ (hm : NeZero (MacroN d e m N)) (hs : ActualProfileSlack d D N (keepReport d e m)),
      letI := hm
      Price (factory choose d e m D N hs) ε

def RepairOffer : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ (e : LiteralEdgeReport d ↪ ℕ) (pad : X d),
    ∃ (r : ℕ) (η : ℝ), 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (hm : NeZero (MacroN d e m N)) (hs : ActualProfileSlack d D N (keepReport d e m)),
        letI := hm
        UniformBankBound (decodedInteger d e pad r m D N)
          (complete (native d pad) r none) η →
        ∀ᶠ t : ℕ in atTop, (factory choose d e m D N hs).repairs t ≤ ε

theorem realization_of_offers (hR : RepairOffer choose) (hP : PriceOffer choose) : Realization 0 := by
  intro ε he T
  obtain ⟨d,hR,hP⟩ := ((hR ε he).and (hP ε he)).exists
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (LiteralEdgeReport d)
  let e : LiteralEdgeReport d ↪ ℕ := ⟨f,hf⟩
  obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure (nativeRoot d)
  let pad := p.1.2 p.2
  obtain ⟨r,η,hη,hR⟩ := hR e pad
  obtain ⟨m,hA,hR,hP⟩ := ((all_banks d e pad r T (lt_min he hη)).and (hR.and (hP e))).exists
  obtain ⟨D,hA,hR,hP⟩ := (hA.and (hR.and hP)).exists
  obtain ⟨N,⟨hm,hs,hshort,hbank⟩,hR,hP⟩ := (hA.and (hR.and hP)).exists
  let _ := hm
  refine ⟨factory choose d e m D N hs,hR hm hs ?_,?_,hP hm hs⟩
  · intro I _ μ read
    exact (hbank I μ read).trans (by gcongr; exact min_le_right _ _)
  · intro a ha hp
    filter_upwards [hshort a ha hp] with t ht
    rw [shortage]
    exact ht.trans (min_le_left _ _)

def ClockTransport : Prop :=
  ∀ (δ : UnitInterval) (_ : 0 < δ.val) (caps : List ℕ) (η : ℝ) (_ : 0 < η),
    ∀ᶠ d : ℕ in atTop, ∀ (e : LiteralEdgeReport d ↪ ℕ) (pad : X d),
    let r := 2*caps.sum + 2
    ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (hm : NeZero (MacroN d e m N)) (hs : ActualProfileSlack d D N (keepReport d e m)),
        letI := hm
        ∃ (I : Type) (inst : Fintype I), letI := inst; ∃ (μ : Probe.Law I) (read : I → Set (PlainWindow d)),
          (∀ᶠ t : ℕ in atTop, (factory choose d e m D N hs).repairs t ≤ (density+1) *
            (Probe.avg μ (fun i => (decodedInteger d e pad r m D N).real (read i)) + η)) ∧
          Probe.avg μ (fun i => (complete (native d pad) r none).real (read i)) ≤
            (actualRootClockLaw δ).real (cappedRootFailure caps) + η

theorem transport_to_repairs (h : ClockTransport choose) : RepairOffer choose := by
  intro ε he
  have hd : 0 < density + 1 := by have := density_pos; positivity
  let η := ε / (density + 1) / 4
  have hη : 0 < η := div_pos (div_pos he hd) (by norm_num)
  obtain ⟨δ,caps,hδ,hcaps⟩ := capped_failure_small hη
  filter_upwards [h δ hδ caps η hη] with d hD
  intro e pad
  refine ⟨2*caps.sum+2,η,hη,?_⟩
  filter_upwards [hD e pad] with m hm
  filter_upwards [hm] with D hD'
  filter_upwards [hD'] with N hN
  intro hne hs
  let _ := hne
  intro hbank
  obtain ⟨I,inst,μ,read,hf,hp⟩ := hN hne hs
  let _ := inst
  filter_upwards [hf] with t ht
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left ((add_le_add_left
    ((hbank I μ read).trans (add_le_add_left hp η)) η)) hd.le).trans
  rw [← le_div_iff₀' hd]
  change _ ≤ ε / (density+1)
  dsimp only [η] at hcaps ⊢
  linarith only [hcaps]

theorem realization_of_transport (h : ClockTransport choose) (p : PriceOffer choose) : Realization 0 :=
  realization_of_offers choose (transport_to_repairs choose h) p


#print axioms shortage
#print axioms realization_of_transport
end Redraw
end Response.SATModel.EnergyBridge.WindowTrace
end
