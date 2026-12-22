module

public import TrueFourCycleCoreOwnedClockKeys
public import TrueFourCycleEagerBraceTransfer
@[expose] public section

/-! True six-sweep brace with a specified ownership quotient.
A core type is one logical coordinate per replica independent of its
caller, and a private type uses the physical owner-resource name.
The exact signed transfer retains clean pathwise ownership and does
not replace it by conditional independence. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival.FirstRead
open MeasureTheory
noncomputable section

variable {O R : Type*}

abbrev OwnedAddress (d : ℕ) (R : Type*) := (Fin d × Option R) × Bool

def ownedAddress {d : ℕ} (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (x : O × Bool) : OwnedAddress d R :=
  ((kind x.1,if kind x.1 ∈ core then none else some (owner x.1)),x.2)

def physicalOfOwned {d : ℕ} (x : OwnedAddress d R) : Fin d × Bool :=
  (x.1.1,x.2)

theorem physicalOfOwned_comp_address {d : ℕ}
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d)) :
    physicalOfOwned ∘ ownedAddress kind owner core = rawKey kind := rfl

def ownedActivePassiveBits {d : ℕ} (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d))
    (i : Fin d) (F G H : Program O ℝ Bool) : Program (OwnedAddress d R) ℝ BraceBits :=
  relabelProgram (ownedAddress kind owner core) (compiledActivePassiveBits kind i F G H)

theorem ownedActivePassiveBits_run_physical {d : ℕ} (kind : O → Fin d) (owner : O → R)
    (core : Finset (Fin d)) (i : Fin d) (F G H : Program O ℝ Bool) (x : RawTwoTape d) :
    (ownedActivePassiveBits kind owner core i F G H).run (x ∘ physicalOfOwned) =
      (((compiledActivePassiveBits kind i F G H).run (x ∘ rawKey kind)).1.map
        (ownedAddress kind owner core),
       ((compiledActivePassiveBits kind i F G H).run (x ∘ rawKey kind)).2) := by
  simp only [ownedActivePassiveBits,run_relabelProgram,Function.comp_assoc,physicalOfOwned_comp_address]

theorem ownedBraceBits_actual_signed_score {d : ℕ} (kind : O → Fin d) (owner : O → R)
    (core : Finset (Fin d)) (i : Fin d) (F G H : Program O ℝ Bool) (x : RawTwoTape d) :
    braceBitsScore ((ownedActivePassiveBits kind owner core i F G H).run (x ∘ physicalOfOwned)).2 =
      activePassiveBrace i (fun y => bitReal (F.run (y ∘ kind)).2)
        (fun y => bitReal (G.run (y ∘ kind)).2) (fun y => bitReal (H.run (y ∘ kind)).2) x := by
  rw [ownedActivePassiveBits_run_physical]
  exact compiledActivePassiveBits_score kind i F G H x

private theorem ownedEagerBraceBits_measurableFibers {X : Type*}
    [MeasurableSpace X] [Fintype O]
    {d : ℕ} (get : X → OwnedAddress d R → ℝ) (hGet : ∀ o, Measurable (fun x => get x o))
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d)) (i : Fin d)
    (children : O → List O) (fuel : ℕ) (tA tB tC : ℝ) (rA rB rC : List O) :
    MeasurableFibers (fun x =>
      (ownedActivePassiveBits kind owner core i (scanner children fuel tA rA)
        (scanner children fuel tB rB) (scanner children fuel tC rC)).run (get x)) := by
  let key := ownedAddress kind owner core
  have h := compiledEagerBraceBits_measurableFibers (fun x o => get x (key o))
    (fun o => hGet (key o)) kind i children fuel tA tB tC rA rB rC
  simpa only [ownedActivePassiveBits,run_relabelProgram,key,Function.comp_def] using
    h.comp (fun z => (z.1.map key,z.2))

theorem frozen_ownedEagerBraceBits_signed_exact [Fintype O] [Fintype R] [DecidableEq R]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {d : ℕ}
    (kind : O → Fin d) (owner : O → R) (core : Finset (Fin d)) (i : Fin d)
    (pins : (Fin d × Bool) → Option ℝ) (children : O → List O) (fuel : ℕ)
    (tA tB tC : ℝ) (rA rB rC : List O) :
    let P := freeze (pins ∘ physicalOfOwned) (ownedActivePassiveBits kind owner core i
      (scanner children fuel tA rA) (scanner children fuel tB rB) (scanner children fuel tC rC))
    let score (r : List (OwnedAddress d R) × BraceBits) := braceBitsScore r.2
    (∫ x, physicalSigned physicalOfOwned P score x ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, logicalSigned physicalOfOwned P score x ∂(PriorityClockLaw.clockMeasure μ) := by
  dsimp only
  let p := ownedActivePassiveBits kind owner core i
      (scanner children fuel tA rA) (scanner children fuel tB rB) (scanner children fuel tC rC)
  let I₀ := OwnedAddress d R ⊕ (Fin d × Bool)
  let pin₀ := pins ∘ (physicalOfOwned : OwnedAddress d R → Fin d × Bool)
  have hm (g : (I₀ → ℝ) → OwnedAddress d R → ℝ) (hg : ∀ q, Measurable (fun x => g x q)) :
      MeasurableFibers (fun x => (freeze pin₀ p).run (g x)) := by
    let g' (x : I₀ → ℝ) (q : OwnedAddress d R) := (pin₀ q).getD (g x q)
    have hg' (q : OwnedAddress d R) : Measurable (fun x => g' x q) := by
      cases hp : pin₀ q
      · simpa [g',hp] using hg q
      · simp [g',hp,measurable_const]
    have h := ownedEagerBraceBits_measurableFibers g' hg' kind owner core i children fuel
      tA tB tC rA rB rC
    simpa only [run_freeze,Function.comp_def,pin₀,p,g'] using
      h.comp (fun z => (z.1.filter (fun o => (pin₀ o).isNone),z.2))
  apply continuous_signed_exact_of_measurable_fibers μ
  · exact (hm (fun x o => x (.inr (physicalOfOwned o))) (fun o => measurable_pi_apply _)).comp Prod.fst
  · exact hm (fun x o => x (.inl o)) (fun o => measurable_pi_apply _)

end
end JSP960.TrueFourCycle

