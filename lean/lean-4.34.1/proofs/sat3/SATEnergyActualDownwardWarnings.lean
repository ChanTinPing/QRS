module

public import SATEnergyActualClauseAddresses
public import Mathlib.Data.List.Induction
@[expose] public section

/-!
# Extend the observed upward BP warnings downward on the same rooted tree

A parent's message into a child comes from the parent's existing other-sign
hits and the actual sibling of that occurrence. On each valid edge the
two directions cannot both be one. The proof uses only the verified
local warning legality and one compatible incoming bit at the root.
-/
noncomputable section
open scoped Classical
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

def upwardHitFrom (r : MarkedPath) (a : TapeAddress) (s : Bool) : Prop :=
  ¬ completeLocalSafe r a s

def childIncoming (r : MarkedPath) (a : TapeAddress) (incoming : Prop) (c : HalfAddress) : Prop :=
  warningRead r (a ++ [(c.1,c.2.1,!c.2.2)]) = true ∧
    (if c.1 then incoming ∨ upwardHitFrom r a false else upwardHitFrom r a true)

def receivedWarning (r : MarkedPath) (incoming : Prop) (a : TapeAddress) : Prop :=
  a.reverseRecOn (motive := fun _ : TapeAddress => Prop) incoming (fun l c pre => childIncoming r l pre c)

theorem receivedWarning_snoc (r : MarkedPath) (incoming : Prop) (a : TapeAddress) (c : HalfAddress) :
    receivedWarning r incoming (a ++ [c]) =
      childIncoming r a (receivedWarning r incoming a) c := by
  unfold receivedWarning
  rw [List.reverseRecOn_concat]

theorem upwardWarning_iff (r : MarkedPath) (a : TapeAddress) (h : completeLocalLegal r a) :
    warningRead r a = true ↔ upwardHitFrom r a true := by
  unfold upwardHitFrom completeLocalLegal at *
  exact h.1.trans ⟨And.left, fun h' => ⟨h',h.2.resolve_left h'⟩⟩

theorem child_edge_compatible
    (r : MarkedPath) (a : TapeAddress) (incoming : Prop) (c : HalfAddress)
    (hl : completeLocalLegal r a)
    (hv : c.2.1 < (actualArm (walkHalves (r 0).1 a) c.1).1)
    (hi : ¬ (warningRead r a = true ∧ incoming)) :
    ¬ (warningRead r (a ++ [c]) = true ∧ childIncoming r a incoming c) := by
  rintro ⟨hchild,hsib,hh⟩
  have hhits : upwardHitFrom r a c.1 := by
    intro hs
    apply hs c.2.1 hv
    rcases c with ⟨s,j,b⟩
    cases b
    · exact ⟨hchild,hsib⟩
    · exact ⟨hsib,hchild⟩
  have hleg := hl.2
  rcases c with ⟨s,j,b⟩
  cases s
  · have hs : completeLocalSafe r a true := hleg.resolve_right hhits
    exact hh hs
  · have hs : completeLocalSafe r a false := hleg.resolve_left hhits
    have ht := (upwardWarning_iff r a hl).mpr hhits
    exact hh.elim (fun h => hi ⟨ht,h⟩) (fun h => h hs)

theorem completeLocalSafe_measurable (a : TapeAddress) (s : Bool) :
    Measurable (fun r : MarkedPath => completeLocalSafe r a s) := by
  apply Measurable.forall
  intro i
  have hf : Measurable (fun r : MarkedPath => (actualArm (walkHalves (r 0).1 a) s).1) :=
    (actualArm_count_measurable s).comp ((walkHalves_measurable a).comp
      (measurable_fst.comp (measurable_pi_apply 0)))
  have h₀ := (warningRead_measurable (a ++ [(s,i,false)])).eq (measurable_const (a := true))
  have h₁ := (warningRead_measurable (a ++ [(s,i,true)])).eq (measurable_const (a := true))
  exact (measurableSet_setOfPred.mp (measurableSet_lt (measurable_const (a := i)) hf)).imp (h₀.and h₁).not

theorem completeLocalLegal_measurable (a : TapeAddress) :
    Measurable (fun r : MarkedPath => completeLocalLegal r a) := by
  exact ((warningRead_measurable a).eq (measurable_const (a := true)) |>.iff
    ((completeLocalSafe_measurable a true).not.and (completeLocalSafe_measurable a false))).and
    ((completeLocalSafe_measurable a true).or (completeLocalSafe_measurable a false))

theorem receivedWarning_measurable {Ω : Type} [MeasurableSpace Ω]
    (R : Ω → MarkedPath) (hR : Measurable R) (base : Ω → Prop) (hb : Measurable base) (a : TapeAddress) :
    Measurable (fun w => receivedWarning (R w) (base w) a) := by
  induction a using List.reverseRecOn with
  | nil => simpa [receivedWarning] using hb
  | append_singleton a c ih =>
    have hs := ((warningRead_measurable (a ++ [(c.1,c.2.1,!c.2.2)])).comp hR).eq (measurable_const (a := true))
    simp_rw [receivedWarning_snoc]
    unfold childIncoming
    rcases c with ⟨s,j,b⟩
    cases s
    · exact hs.and ((completeLocalSafe_measurable a true).comp hR).not
    · exact hs.and (ih.or ((completeLocalSafe_measurable a false).comp hR).not)

theorem receivedWarning_compatible (r : MarkedPath) (base : Prop)
    (hb : ¬(warningRead r [] = true ∧ base))
    (hlocal : ∀ a : TapeAddress,a ∈ boundedAddresses (a.length+1) (r 0).1 → completeLocalLegal r a)
    (a : TapeAddress) (ha : a ∈ boundedAddresses a.length (r 0).1) :
    ¬(warningRead r a = true ∧ receivedWarning r base a) := by
  induction a using List.reverseRecOn with
  | nil => simpa [receivedWarning] using hb
  | append_singleton a c ih =>
    have he : a ++ [c] ∈ boundedAddresses (a.length+1) (r 0).1 := by
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using ha
    have hc := (append_mem_boundedAddresses (r 0).1 a c).mp he
    have hv : a ∈ boundedAddresses (a.length+1) (r 0).1 :=
      ((mem_next_boundedAddresses a.length (r 0).1 a).mp hc.1).1
    rw [receivedWarning_snoc]
    exact child_edge_compatible r a (receivedWarning r base a) c (hlocal a hv) hc.2 (ih hc.1)

#print axioms child_edge_compatible
#print axioms receivedWarning_measurable
#print axioms receivedWarning_compatible
end Response.SATModel.EnergyBridge