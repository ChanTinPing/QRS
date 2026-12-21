module

public import SATEnergyActualWarningTrajectory
@[expose] public section

/-!
# The actual finite address set is a measurable read of the bare half

A universal address carries the sign, true occurrence index, and
sibling position at each step. The random finite shape is encoded
by its set of reachable addresses, not by arbitrary names for
otherwise indistinguishable children.
-/
noncomputable section
open scoped Classical
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

abbrev TapeAddress := List HalfAddress

theorem actualArm_count_measurable (s : Bool) :
    Measurable (fun p : WholeHalf => (actualArm p s).1) := by
  have hf : Measurable (fun z : CountedReport Response.SAT.Input => z.1) :=
    measurable_of_sigma_components (fun k => measurable_const (a := k))
  cases s
  · exact hf.comp (measurable_snd.comp (measurable_pi_apply 1))
  · exact hf.comp (measurable_fst.comp (measurable_pi_apply 1))

def boundedAddresses : (d : ℕ) → WholeHalf → Finset TapeAddress
  | 0,_ => {[]}
  | d+1,p => insert [] ((univ : Finset Bool).biUnion fun s =>
    (univ : Finset (Fin (actualArm p s).1)).biUnion fun i =>
      (univ : Finset Bool).biUnion fun b =>
        (boundedAddresses d (actualChild p s i b)).image (List.cons (s,i.val,b)))

@[simp] theorem nil_mem_boundedAddresses (d : ℕ) (p : WholeHalf) : [] ∈ boundedAddresses d p := by
  cases d <;> simp [boundedAddresses]

theorem cons_mem_boundedAddresses (d : ℕ) (p : WholeHalf) (a : HalfAddress) (l : TapeAddress) :
    a::l ∈ boundedAddresses (d+1) p ↔
      a.2.1 < (actualArm p a.1).1 ∧ l ∈ boundedAddresses d (wholeChild a p) := by
  constructor
  · intro h
    have hb : a::l ∈ ((univ : Finset Bool).biUnion fun s =>
        (univ : Finset (Fin (actualArm p s).1)).biUnion fun i =>
          (univ : Finset Bool).biUnion fun b =>
            (boundedAddresses d (actualChild p s i b)).image (List.cons (s,i.val,b))) := by
      simpa only [boundedAddresses,mem_insert,List.cons_ne_nil,false_or] using h
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
    obtain ⟨b,_,hh⟩ := mem_biUnion.mp hi
    obtain ⟨u,hu,he⟩ := mem_image.mp hh
    have haddr : (s,i.val,b) = a := (List.cons.inj he).1
    have htail : u = l := (List.cons.inj he).2
    subst a
    subst u
    exact ⟨i.isLt,hu⟩
  · rintro ⟨ha,hm⟩
    rcases a with ⟨s,i,b⟩
    change _ ∈ insert [] _
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨s,mem_univ _, ?_⟩)
    refine mem_biUnion.mpr ⟨⟨i,ha⟩,mem_univ _, ?_⟩
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr ⟨l,hm,rfl⟩⟩

theorem boundedAddresses_measurable (d : ℕ) :
    Measurable (boundedAddresses d) := by
  rw [measurable_finset_iff]
  induction d with
  | zero =>
    intro a
    exact measurable_const
  | succ d ih =>
    intro a
    cases a with
    | nil =>
      have he : (fun p : WholeHalf => [] ∈ boundedAddresses (d+1) p) = fun _ => True :=
        funext (fun p => propext ⟨fun _ => trivial,fun _ => nil_mem_boundedAddresses _ p⟩)
      rw [he]
      exact measurable_const
    | cons a l =>
      have he : (fun p : WholeHalf => a::l ∈ boundedAddresses (d+1) p) =
          (fun p => a.2.1 < (actualArm p a.1).1 ∧ l ∈ boundedAddresses d (wholeChild a p)) :=
        funext (fun p => propext (cons_mem_boundedAddresses d p a l))
      rw [he]
      apply Measurable.and
      · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (actualArm_count_measurable a.1))
      · exact (ih l).comp (wholeChild_measurable a)

theorem boundedAddresses_length (d : ℕ) (p : WholeHalf) (l : TapeAddress)
    (h : l ∈ boundedAddresses d p) : l.length ≤ d := by
  induction d generalizing p l with
  | zero =>
    have he : l = [] := mem_singleton.mp h
    subst l
    rfl
  | succ d ih =>
    cases l with
    | nil => simp
    | cons a l =>
      have hl := (cons_mem_boundedAddresses d p a l).mp h
      exact Nat.succ_le_succ (ih _ _ hl.2)

#print axioms cons_mem_boundedAddresses
#print axioms boundedAddresses_measurable
end Response.SATModel.EnergyBridge