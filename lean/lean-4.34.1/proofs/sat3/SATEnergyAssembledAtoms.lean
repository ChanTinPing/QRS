module

public import SATEnergyAssembledHalf
@[expose] public section

/-!
# Exact finite-window atom for the actual glued conditional history

Each compatible output word has one child code at every actual
physical slot. The raw mass is exactly the product of the child
atoms; the one local BP selection is the original finite window
normalizer. This compares the same reported words, not only their
outgoing warning bit.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter Finset Response.ER
namespace Response.SATModel.EnergyBridge

def childrenOfCode (p : WholeHalf) (S : TrueAddressCode) : ChildCodeFamily p :=
  fun c => subAddressCode (physicalChildAddress p c) S

theorem childOfCode_supported (p : WholeHalf) (S : TrueAddressCode) (d : ℕ)
    (hs : S ⊆ boundedAddresses (d+1) p) (c : PhysicalChildIndex p) :
    childrenOfCode p S c ⊆ boundedAddresses d (indexedPhysicalHalf p c) := by
  intro a ha
  exact ((cons_mem_boundedAddresses d p (physicalChildAddress p c) a).mp
    (hs ((mem_subAddressCode _ _ _).mp ha))).2

theorem joinedCodes_supported (p : WholeHalf) (w : Bool) (S : ChildCodeFamily p) (d : ℕ)
    (h : ∀ c,S c ⊆ boundedAddresses d (indexedPhysicalHalf p c)) :
    joinedCodes p w S ⊆ boundedAddresses (d+1) p := by
  intro l hl
  rcases mem_union.mp hl with hl|hl
  · have he : l=[] := by
      cases w
      · simp at hl
      · simpa only [Bool.true_eq,ite_true,mem_singleton] using hl
    subst l
    exact nil_mem_boundedAddresses _ p
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact (cons_mem_boundedAddresses d p (physicalChildAddress p j) a).mpr ⟨j.2.1.isLt,h j ha⟩

theorem joinedCodes_decompose {p : WholeHalf} {S : TrueAddressCode} {d : ℕ}
    (hs : S ⊆ boundedAddresses (d+1) p) :
    joinedCodes p (decide ([] ∈ S)) (childrenOfCode p S) = S := by
  ext l
  cases l with
  | nil => simp
  | cons a l =>
    by_cases ha : a.2.1 < (actualArm p a.1).1
    · let c : PhysicalChildIndex p := ⟨a.1,⟨a.2.1,ha⟩,a.2.2⟩
      change physicalChildAddress p c :: l ∈ joinedCodes p (decide ([] ∈ S)) (childrenOfCode p S) ↔ _
      rw [cons_mem_joinedCodes]
      exact mem_subAddressCode _ _ _
    · constructor
      · intro hh
        rcases mem_union.mp hh with he|he
        · cases h : decide ([] ∈ S) <;> simp [h] at he
        · obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
          obtain ⟨b,_,he⟩ := mem_image.mp hc
          obtain ⟨he,_⟩ := List.cons.inj he
          exact (ha (he ▸ c.2.1.isLt)).elim
      · exact fun he => (ha ((cons_mem_boundedAddresses d p a l).mp (hs he)).1).elim

theorem joinedCodes_iff {p : WholeHalf} {S : TrueAddressCode} {d : ℕ}
    (hs : S ⊆ boundedAddresses (d+1) p) (w : Bool) (a : ChildCodeFamily p) :
    joinedCodes p w a = S ↔ w = decide ([] ∈ S) ∧ a = childrenOfCode p S := by
  constructor
  · intro he
    constructor
    · have hw : w = true ↔ [] ∈ S := by rw [← he,nil_mem_joinedCodes]
      cases w <;> simp_all
    · funext c
      ext l
      rw [childrenOfCode,mem_subAddressCode,← he,cons_mem_joinedCodes]
  · rintro ⟨rfl,rfl⟩
    exact joinedCodes_decompose hs

theorem childRootSafe_decompose (p : WholeHalf) (S : TrueAddressCode) (s : Bool) :
    rootArmCodesSafe p s (childrenOfCode p S) ↔ codeSafe p s S := by
  unfold rootArmCodesSafe codeSafe
  constructor
  · intro h i hi
    simpa [childrenOfCode,physicalChildAddress] using h ⟨i,hi⟩
  · intro h i
    simpa [childrenOfCode,physicalChildAddress] using h i.val i.isLt

theorem codedStep_factor (p : WholeHalf) (S : TrueAddressCode) (d : ℕ) :
    codedEntry (d+1) p S = if codeLegal p S then
      (∏ c : PhysicalChildIndex p,
        codedEntry d (indexedPhysicalHalf p c) (childrenOfCode p S c)) / windowNormalizer p
      else 0 := by
  rw [codedEntry]
  split_ifs
  · unfold indexedPhysicalHalf childrenOfCode physicalChildAddress
    rw [Fintype.prod_sigma]
    simp only [Fintype.prod_bool,Fintype.prod_prod_type]
    simp only [← Fin.prod_univ_eq_prod_range,mul_comm]
  · rfl

theorem visibleOneNormalizer_pos (p : WholeHalf) (hp : goodBare p) : 0 < windowNormalizer p := by
  have h := bareArm_pos_of_interior (actualArm p true) (actualArm_interior hp.2 true)
  unfold windowNormalizer fieldW
  nlinarith [mul_nonneg (sub_nonneg.mpr (bareArmValue (actualArm p true)).property.2)
    (bareArmValue (actualArm p false)).property.1]

#print axioms joinedCodes_iff
#print axioms codedStep_factor
end Response.SATModel.EnergyBridge
