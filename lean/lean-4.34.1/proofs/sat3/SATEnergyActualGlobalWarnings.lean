module

public import SATEnergyJointBareWarning
@[expose] public section

/-!
# A single measurable warning assignment on every physical address

Positive-mass reports obey every local BP check visible in that
window. Each address bit is read at its own finite depth and never
changes afterward. Thus one common marked space carries simultaneous
local legality, including all countably many actual addresses.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Finset
namespace Response.SATModel.EnergyBridge

abbrev MarkedPath := ℕ → WholeHalf × TrueAddressCode

def subWord : TapeAddress → TrueAddressCode → TrueAddressCode
  | [],S => S
  | a::l,S => subWord l (subAddressCode a S)

theorem mem_subWord (a b : TapeAddress) (S : TrueAddressCode) :
    b ∈ subWord a S ↔ a ++ b ∈ S := by
  induction a generalizing S with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (mem_subAddressCode a S (l ++ b))

theorem actualConditional_positive_ae (d : ℕ) (p : WholeHalf) :
    ∀ᵐ S ∂actualTapeSpec.conditionalTape d p,0 < implementedWordWeight d p S := by
  rw [ae_iff]
  change Measure.sum (fun S => implementedWordWeight d p S • Measure.dirac S)
    {S | ¬0 < implementedWordWeight d p S} = 0
  rw [Measure.sum_apply _ (DiscreteMeasurableSpace.forall_measurableSet _)]
  apply (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr
  intro S
  by_cases h : 0 < implementedWordWeight d p S
  · simp [_root_.smul_apply,Measure.dirac_apply,Set.indicator]
  · have hz : implementedWordWeight d p S = 0 := le_antisymm (le_of_not_gt h) bot_le
    simp [hz]

theorem jointBareWarningLaw_supported :
    ∀ᵐ r ∂jointBareWarningLaw,∀ d,
      goodBare (r d).1 ∧ (r d).2 ⊆ boundedAddresses d (r d).1 ∧
        0 < codedEntry d (r d).1 (r d).2 := by
  rw [ae_all_iff]
  intro d
  let P := fun x : WholeHalf × TrueAddressCode => goodBare x.1 ∧ 0 < implementedWordWeight d x.1 x.2
  have hm : MeasurableSet {x | P x} := by
    have hw : Measurable (fun x : WholeHalf × TrueAddressCode => implementedWordWeight d x.1 x.2) :=
      measurable_from_prod_countable_left (implementedWordWeight_measurable d)
    exact (goodBare_measurable.preimage measurable_fst).inter (measurableSet_lt measurable_const hw)
  have h1 : ∀ᵐ x ∂(wholeBareLaw ⊗ₘ actualTapeSpec.conditionalTape d), P x := by
    apply Measure.ae_compProd_of_ae_ae hm
    filter_upwards [goodBare_ae] with p h
    exact (actualConditional_positive_ae d p).mono (fun _ hS => ⟨h,hS⟩)
  have he : Measurable (fun r : MarkedPath => r d) := measurable_pi_apply d
  have hx : ∀ᵐ r ∂jointBareWarningLaw,P (r d) :=
    (ae_map_iff he.aemeasurable hm).mp (by rwa [jointBareWarningLaw_window])
  filter_upwards [hx] with r hr
  rcases hr with ⟨h,hh⟩
  by_cases hs : (r d).2 ⊆ boundedAddresses d (r d).1
  · exact ⟨h,hs,by simpa [implementedWordWeight,h,hs] using hh⟩
  · simp [implementedWordWeight,h,hs] at hh

theorem codedEntry_pos_at (d : ℕ) (p : WholeHalf) (S : TrueAddressCode)
    (hp : goodBare p) (h : 0 < codedEntry d p S)
    (a : TapeAddress) (ha : a ∈ boundedAddresses d p) (hl : a.length < d) :
    codeLegal (walkHalves p a) (subWord a S) := by
  induction d generalizing p S a with
  | zero => omega
  | succ d ih =>
    cases a with
    | nil =>
      change codeLegal p S
      by_contra hc
      simp [codedEntry,hc] at h
    | cons a l =>
      have ha' := (cons_mem_boundedAddresses d p a l).mp ha
      rcases a with ⟨s,i,b⟩
      let q := wholeChild (s,i,b) p
      let T := subAddressCode (s,i,b) S
      have hq : goodBare q := ⟨wholeChild_coherent (s,i,b) hp.1,fun r => hp.2 ((s,i,b)::r)⟩
      have hz : 0 < codedEntry d q T := by
        have hr : 0 ≤ codedEntry d q T := by
          rw [codedEntry_is_actual_weight _ _ _ hq.1 hq.2]
          exact (physicalTapeLaw d q).nonneg _
        by_contra hn
        have he : codedEntry d q T = 0 := le_antisymm (le_of_not_gt hn) hr
        have hi : i ∈ range (actualArm p s).1 := mem_range.mpr ha'.1
        have hprod : (∏ j ∈ range (actualArm p s).1,
            codedEntry d (wholeChild (s,j,false) p) (subAddressCode (s,j,false) S) *
            codedEntry d (wholeChild (s,j,true) p) (subAddressCode (s,j,true) S)) = 0 := by
          apply prod_eq_zero hi
          cases b
          · rw [show codedEntry d (wholeChild (s,i,false) p) (subAddressCode (s,i,false) S) = 0 from he,zero_mul]
          · rw [show codedEntry d (wholeChild (s,i,true) p) (subAddressCode (s,i,true) S) = 0 from he,mul_zero]
        cases s <;> simp only [codedEntry,hprod,zero_mul,mul_zero,zero_div,ite_self,lt_self_iff_false] at h
      exact ih q T hq hz l ha'.2 (Nat.lt_of_succ_lt_succ hl)

def warningRead (r : MarkedPath) (a : TapeAddress) : Bool :=
  decide (a ∈ (r a.length).2)

theorem warningRead_measurable (a : TapeAddress) : Measurable (fun r => warningRead r a) :=
  (Measurable.of_discrete (f := fun S : TrueAddressCode => decide (a ∈ S))).comp
    (measurable_snd.comp (measurable_pi_apply a.length))

theorem warningRead_eq_window {r : MarkedPath}
    (h : ∀ d,(r d).2 = trimAddressCode d (r (d+1)).2)
    (a : TapeAddress) {d : ℕ} (hd : a.length ≤ d) :
    warningRead r a = true ↔ a ∈ (r d).2 := by
  induction d,hd using Nat.le_induction with
  | base =>
    unfold warningRead
    simp only [decide_eq_true_eq]
  | succ d hd ih =>
    rw [ih,h d]
    exact ⟨fun he => (mem_filter.mp he).1,fun he => mem_filter.mpr ⟨he,hd⟩⟩

def completeLocalSafe (r : MarkedPath) (a : TapeAddress) (s : Bool) : Prop :=
  ∀ i : ℕ,i < (actualArm (walkHalves (r 0).1 a) s).1 →
    ¬ (warningRead r (a ++ [(s,i,false)]) = true ∧ warningRead r (a ++ [(s,i,true)]) = true)

def completeLocalLegal (r : MarkedPath) (a : TapeAddress) : Prop :=
  (warningRead r a = true ↔ ¬ completeLocalSafe r a true ∧ completeLocalSafe r a false) ∧
    (completeLocalSafe r a true ∨ completeLocalSafe r a false)

theorem jointBareWarningLaw_all_local_legal :
    ∀ᵐ r ∂jointBareWarningLaw,∀ a : TapeAddress,
      a ∈ boundedAddresses (a.length+1) (r 0).1 → completeLocalLegal r a := by
  filter_upwards [jointBareWarningLaw_supported,jointBareWarningLaw_coherent] with r hs hc
  intro a ha
  let d := a.length+1
  have ht (n : ℕ) := (hc n).2
  have hw := hs d
  rw [(hc d).1] at hw
  have hL := codedEntry_pos_at d (r 0).1 (r d).2 hw.1 hw.2.2 a ha (Nat.lt_succ_self _)
  have he (s : Bool) : completeLocalSafe r a s ↔ codeSafe (walkHalves (r 0).1 a) s (subWord a (r d).2) := by
    unfold completeLocalSafe codeSafe
    have hf (i : ℕ) := warningRead_eq_window ht (a ++ [(s,i,false)]) (d := d) (by simp [d])
    have hg (i : ℕ) := warningRead_eq_window ht (a ++ [(s,i,true)]) (d := d) (by simp [d])
    simp only [mem_subWord,hf,hg]
  have hroot : warningRead r a = true ↔ [] ∈ subWord a (r d).2 := by
    rw [warningRead_eq_window ht a (Nat.le_succ _),mem_subWord,List.append_nil]
  simpa only [completeLocalLegal,he,hroot,codeLegal] using hL

#print axioms jointBareWarningLaw_supported
#print axioms warningRead_measurable
#print axioms jointBareWarningLaw_all_local_legal
end Response.SATModel.EnergyBridge