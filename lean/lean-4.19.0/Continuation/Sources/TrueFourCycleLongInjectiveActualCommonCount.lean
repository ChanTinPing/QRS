module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostShortCurvature
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Number of genuinely shared positive births, not the length of
the earlier trunk before the *last* shared birth. -/
def longInjectiveCommonBirthCount (W V : DegreeGateWord) : ℕ :=
  (degree_gate_shared_has_cut W V).choose

theorem longInjective_common_count_spec (W V : DegreeGateWord) :
    longInjectiveCommonBirthCount W V≤W.length ∧
    longInjectiveCommonBirthCount W V≤V.length ∧
    ∀ j,DegreeGateSharedIndex W V j↔j<longInjectiveCommonBirthCount W V :=
  (degree_gate_shared_has_cut W V).choose_spec

theorem longInjective_common_count_unique (W V : DegreeGateWord) {m : ℕ}
    (h : ∀ j,DegreeGateSharedIndex W V j↔j<m) :
    longInjectiveCommonBirthCount W V=m := by
  let n := longInjectiveCommonBirthCount W V
  have H := (longInjective_common_count_spec W V).2.2
  have h1 := ((h n).symm.trans (H n))
  have h2 := ((H m).symm.trans (h m))
  change n=m
  by_contra hc
  rcases lt_or_gt_of_ne hc with hlt|hgt
  · have E := h1.mp hlt
    omega
  · have E := h2.mp hgt
    omega

theorem longInjective_common_count_zero_iff (W V : DegreeGateWord) :
    longInjectiveCommonBirthCount W V=0 ↔ ¬DegreeGateSharedIndex W V 0 := by
  have H := (longInjective_common_count_spec W V).2.2 0
  rw [H]
  omega

theorem longInjective_common_one_not_empty (W V : DegreeGateWord)
    (h : ∀ j,DegreeGateSharedIndex W V j↔j<0+1) :
    longInjectiveCommonBirthCount W V=1 ∧ DegreeGateSharedIndex W V 0 := by
  exact ⟨longInjective_common_count_unique W V h,(h 0).2 (by omega)⟩

theorem longInjective_common_count_swap (W V : DegreeGateWord) :
    longInjectiveCommonBirthCount W V=longInjectiveCommonBirthCount V W := by
  apply longInjective_common_count_unique
  intro j
  have h := (longInjective_common_count_spec V W).2.2 j
  refine (show DegreeGateSharedIndex W V j↔DegreeGateSharedIndex V W j from ?_).trans h
  exact ⟨fun ⟨hW,hV,H⟩=>⟨hV,hW,H.symm⟩,fun ⟨hV,hW,H⟩=>⟨hW,hV,H.symm⟩⟩

def longInjectiveCommonCount (z : DegreeGateHostMarkedObject) : ℕ :=
  longInjectiveCommonBirthCount z.2.1.1 z.2.1.2

def longInjectiveRawRect (L : ℕ) (z : DegreeGateHostMarkedObject) : Prop :=
  z.2.1.1.length-longInjectiveCommonCount z≤L ∧
    z.2.1.2.length-longInjectiveCommonCount z≤L

theorem longInjective_raw_rect_native_positive (L k : ℕ) (z : DegreeGateHostMarkedObject)
    (hk : ∀ j,DegreeGateSharedIndex z.2.1.1 z.2.1.2 j↔j<k+1) :
    ¬longInjectiveRawRect L z ↔
      k+1+L<z.2.1.1.length ∨ k+1+L<z.2.1.2.length := by
  unfold longInjectiveRawRect longInjectiveCommonCount
  rw [longInjective_common_count_unique z.2.1.1 z.2.1.2 hk]
  omega

theorem longInjective_raw_rect_native_empty (L : ℕ) (z : DegreeGateHostMarkedObject)
    (h0 : ¬DegreeGateSharedIndex z.2.1.1 z.2.1.2 0) :
    longInjectiveRawRect L z ↔ z.2.1.1.length≤L ∧ z.2.1.2.length≤L := by
  unfold longInjectiveRawRect longInjectiveCommonCount
  rw [(longInjective_common_count_zero_iff z.2.1.1 z.2.1.2).mpr h0]
  simp only [Nat.sub_zero]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
