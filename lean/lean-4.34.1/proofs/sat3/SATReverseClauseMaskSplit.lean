module

public import SATReverseRoutedMasks
@[expose] public section

/-! The path can be in only one sibling, so the pair charge is the
sum of two *disjoint* charges. No product of selected marginals is used. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

theorem finiteBareCell_finite (n : ℕ) (s : BareShape n) : IsFiniteMeasure (finiteBareCell n s) := by
  unfold finiteBareCell reportCavity
  infer_instance

def prefixedHalf (n r : ℕ) (ξ : Measure A) (x : A→InteriorField)
    (s t : BareShape n) (b a : Bool) (v : List RouteDigit) :=
  actualShapeMass n s *
    alongside ξ x (finiteBareCell n t) (cutRead n) b n (finiteBareCell n s)
      ((menuAt n r).2.prefixRead s (pairSide a) v).law

theorem alongside_same (n : ℕ) (ξ : Measure A) [SigmaFinite ξ] (x : A→InteriorField)
    (t : BareShape n) (b : Bool) (ν : Measure (FieldWindow n)) :
    alongside ξ x (finiteBareCell n t) (cutRead n) b n ν ν=0 :=
  reverseRefreshBill_retain _ _ _ _ _

theorem split_prefixed (n r : ℕ) (ξ : Measure A) [SigmaFinite ξ] (x : A→InteriorField)
    (s t : BareShape n) (b : Bool) (v : List RouteDigit) (hv : v.length=r+1) :
    actualShapeMass n s * actualShapeMass n t *
      reverseRefreshBill ξ x ((finiteBareCell n s).prod (finiteBareCell n t))
        ((maskLeft n s v).law.prod (maskRight n t v).law) (pairCutRead n) b =
    actualShapeMass n t*prefixedHalf n r ξ x s t b false v +
    actualShapeMass n s*prefixedHalf n r ξ x t s b true v := by
  let _ := finiteBareCell_finite n s
  let _ := finiteBareCell_finite n t
  rw [maskLeft,maskRight,hv,ite_eq_right (Nat.succ_ne_zero r),
    ite_eq_right (Nat.succ_ne_zero r),Nat.add_sub_cancel]
  let M := (menuAt n r).2
  let L := M.prefixRead s (pairSide false) v
  let R := M.prefixRead t (pairSide true) v
  let μ := finiteBareCell n s
  let ν := finiteBareCell n t
  let f := fun (α β : Measure (FieldWindow n))=>reverseRefreshBill ξ x (μ.prod ν) (Measure.prod α β) (pairCutRead n) b
  have hr : f μ R.law=alongside ξ x μ (cutRead n) b n ν R.law :=
    reverseRefreshBill_swap n ξ x ν R.law μ b
  have hsplit : L.law=μ ∨ R.law=ν := by
    by_cases h : v.head?=some (pairSide false)
    · have ht : v.head?≠some (pairSide true) := by rw [h]; decide
      right
      unfold R
      rw [AddressMenu.prefixRead,ite_eq_right ht]
      rfl
    · left
      unfold L
      rw [AddressMenu.prefixRead,ite_eq_right h]
      rfl
  have hz : f μ ν=0 := reverseRefreshBill_retain _ _ _ _ _
  have he : f L.law R.law=f L.law ν + f μ R.law := by
    rcases hsplit with h|h
    · rw [h,hz,zero_add]
    · rw [h,hz,add_zero]
  change _ * f L.law R.law =
    _ * (_ * f L.law ν) + _ * (_ * alongside ξ x μ (cutRead n) b n ν R.law)
  rw [he,hr,mul_add]
  ac_rfl

#print axioms split_prefixed
end Response.SATModel.ReverseReport
