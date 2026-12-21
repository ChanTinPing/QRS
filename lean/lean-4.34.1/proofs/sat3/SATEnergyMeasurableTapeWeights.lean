module

public import SATEnergyActualTapeCode
public import SATEnergyActualTapeWeights
@[expose] public section

/-!
# The probability of each finite warning word is measurable in the bare tree

The record code gives the flags themselves. Variable degree enters
only in the upper limits of finite products and in the local legal
test. Both can be read by first reading the discrete physical count.
The positive-denominator region contains the actual a.s. bare law.
-/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Finset Response.ER Response.ER.Probe
namespace Response.SATModel.EnergyBridge

def codeSafe (p : WholeHalf) (s : Bool) (S : TrueAddressCode) : Prop :=
  ∀ i : ℕ,i < (actualArm p s).1 → ¬ ([(s,i,false)] ∈ S ∧ [(s,i,true)] ∈ S)

def codeLegal (p : WholeHalf) (S : TrueAddressCode) : Prop :=
  (([] ∈ S) ↔ ¬codeSafe p true S ∧ codeSafe p false S) ∧
    (codeSafe p true S ∨ codeSafe p false S)

theorem codeSafe_measurable (s : Bool) (S : TrueAddressCode) :
    Measurable (fun p => codeSafe p s S) := by
  let f : ℕ → Prop := fun k => ∀ i : ℕ,i < k → ¬ ([(s,i,false)] ∈ S ∧ [(s,i,true)] ∈ S)
  exact (Measurable.of_discrete (f := f)).comp (actualArm_count_measurable s)

theorem codeLegal_measurable (S : TrueAddressCode) :
    Measurable (fun p => codeLegal p S) :=
  (measurable_const.iff ((codeSafe_measurable true S).not.and (codeSafe_measurable false S))).and
    ((codeSafe_measurable true S).or (codeSafe_measurable false S))

def windowNormalizer (p : WholeHalf) : ℝ :=
  fieldW (bareArmValue (actualArm p true)).val (bareArmValue (actualArm p false)).val

theorem windowNormalizer_measurable : Measurable windowNormalizer := by
  have hL : Measurable (fun p : WholeHalf => (bareArmValue (actualArm p true)).val) :=
    (measurable_subtypeVal.comp bareArmValue_meas).comp (measurable_fst.comp (measurable_pi_apply 1))
  have hR : Measurable (fun p : WholeHalf => (bareArmValue (actualArm p false)).val) :=
    (measurable_subtypeVal.comp bareArmValue_meas).comp (measurable_snd.comp (measurable_pi_apply 1))
  exact (hL.add hR).sub (hL.mul hR)

def codedEntry : ℕ → WholeHalf → TrueAddressCode → ℝ
  | 0,p,S => if [] ∈ S then (p 0).val else 1-(p 0).val
  | d+1,p,S =>
    if codeLegal p S then
      ((∏ i ∈ range (actualArm p true).1,
          codedEntry d (wholeChild (true,i,false) p) (subAddressCode (true,i,false) S) *
          codedEntry d (wholeChild (true,i,true) p) (subAddressCode (true,i,true) S)) *
       (∏ i ∈ range (actualArm p false).1,
          codedEntry d (wholeChild (false,i,false) p) (subAddressCode (false,i,false) S) *
          codedEntry d (wholeChild (false,i,true) p) (subAddressCode (false,i,true) S))) /
        windowNormalizer p
    else 0

private theorem measurable_bounded_prod {A : Type} [MeasurableSpace A]
    {N : A → ℕ} (hN : Measurable N) {r : ℕ → A → ℝ} (hr : ∀ i,Measurable (r i)) :
    Measurable (fun x => ∏ i ∈ range (N x),r i x) := by
  let f : A × ℕ → ℝ := fun p => ∏ i ∈ range p.2,r i p.1
  have hMeas : Measurable f := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun x => ∏ i ∈ range n,r i x)
    exact Finset.measurable_prod (range n) (fun i _ => hr i)
  exact hMeas.comp (measurable_id.prodMk hN)

theorem codedEntry_measurable (d : ℕ) (S : TrueAddressCode) :
    Measurable (fun p => codedEntry d p S) := by
  induction d generalizing S with
  | zero =>
    have h : Measurable (fun p : WholeHalf => (p 0).val) :=
      measurable_subtypeVal.comp (measurable_pi_apply 0)
    exact Measurable.ite (measurable_const (a := [] ∈ S)).setOf h (measurable_const.sub h)
  | succ d ih =>
    have hArm (s : Bool) : Measurable (fun p : WholeHalf => ∏ i ∈ range (actualArm p s).1,
        codedEntry d (wholeChild (s,i,false) p) (subAddressCode (s,i,false) S) *
        codedEntry d (wholeChild (s,i,true) p) (subAddressCode (s,i,true) S)) :=
      measurable_bounded_prod (actualArm_count_measurable s) (fun i =>
        ((ih _).comp (wholeChild_measurable (s,i,false))).mul
          ((ih _).comp (wholeChild_measurable (s,i,true))))
    exact Measurable.ite ((codeLegal_measurable S).setOf)
      (((hArm true).mul (hArm false)).div windowNormalizer_measurable) measurable_const

private theorem codedArmSafe_iff (d : ℕ) (p : WholeHalf) (s : Bool) (S : TrueAddressCode) :
    physicalArmSafe d p s (fun i =>
      (decodeTape d (actualChild p s i false) (subAddressCode (s,i.val,false) S),
       decodeTape d (actualChild p s i true) (subAddressCode (s,i.val,true) S))) ↔ codeSafe p s S := by
  have he (i : Fin (actualArm p s).1) (b : Bool) :
      physicalTapeBit d (actualChild p s i b)
        (decodeTape d (actualChild p s i b) (subAddressCode (s,i.val,b) S)) = true ↔
      [(s,i.val,b)] ∈ S := by
    cases d <;> simp [physicalTapeBit,decodeTape]
  constructor
  · intro h i hi hb
    exact h ⟨i,hi⟩ ⟨(he ⟨i,hi⟩ false).mpr hb.1,(he ⟨i,hi⟩ true).mpr hb.2⟩
  · intro h i hb
    exact h i.val i.isLt ⟨(he i false).mp hb.1,(he i true).mp hb.2⟩

theorem codedEntry_is_actual_weight (d : ℕ) (p : WholeHalf) (S : TrueAddressCode)
    (hp : windowCoherent p) (hi : halfInterior p) :
    codedEntry d p S = (physicalTapeLaw d p).w (decodeTape d p S) := by
  induction d generalizing p S with
  | zero =>
    by_cases h : [] ∈ S <;> simp [codedEntry,physicalTapeLaw,decodeTape,booleanProbe,h]
  | succ d ih =>
    let L : PhysicalArmTape d p true := fun i =>
      (decodeTape d (actualChild p true i false) (subAddressCode (true,i.val,false) S),
       decodeTape d (actualChild p true i true) (subAddressCode (true,i.val,true) S))
    let R : PhysicalArmTape d p false := fun i =>
      (decodeTape d (actualChild p false i false) (subAddressCode (false,i.val,false) S),
       decodeTape d (actualChild p false i true) (subAddressCode (false,i.val,true) S))
    change codedEntry (d+1) p S = (physicalTapeStep d p
      (fun s i b => physicalTapeLaw d (actualChild p s i b))).w (decide ([] ∈ S),L,R)
    rw [physicalTapeStep_weight d p _ hi (fun s i b =>
      physicalTapeLaw_bit_mass d _ (wholeChild_coherent (s,i.val,b) hp) (actualChild_interior hi s i b))]
    have hc (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) :
        (physicalTapeLaw d (actualChild p s i b)).w
          (decodeTape d (actualChild p s i b) (subAddressCode (s,i.val,b) S)) =
        codedEntry d (wholeChild (s,i.val,b) p) (subAddressCode (s,i.val,b) S) :=
      (ih _ _ (wholeChild_coherent (s,i.val,b) hp) (actualChild_interior hi s i b)).symm
    have hb : (decide ([] ∈ S) =
        decide (rootHardFalse (physicalArmSafe d p true) (physicalArmSafe d p false) (L,R)) ∧
        rootCompatible (physicalArmSafe d p true) (physicalArmSafe d p false) (L,R)) =
        codeLegal p S := by
      have hL : physicalArmSafe d p true L ↔ codeSafe p true S := codedArmSafe_iff d p true S
      have hR : physicalArmSafe d p false R ↔ codeSafe p false S := codedArmSafe_iff d p false S
      apply propext
      rw [rootCompatible,rootHardFalse]
      simp only [codeLegal,decide_eq_decide,hL,hR]
    simp only [hb]
    unfold L R
    simp_rw [hc]
    rw [codedEntry]
    simp only [windowNormalizer,Finset.prod_range]

#print axioms codedEntry_measurable
#print axioms codedEntry_is_actual_weight
end Response.SATModel.EnergyBridge