module

public import CriticalQuerySeededReferenceHistory
public import CriticalQuerySeededReferenceHellinger
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def seededReferenceVisibleKernel (r s T W : ℕ) (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (h : List (IntegerAction W)) : FiniteLaw (IntegerAction W) :=
  if seededReferenceKnown s W h≤T ∧ forestPlantedVisibleWidth s W h≠0 then
    mapLaw (iidPhysicalOffspring q hq hq1 (r-seededReferenceKnown s W h) W) some
  else dummy none

omit [Fintype V] in
theorem seeded_reference_tape_truncate (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x y : Finset V→Bool) (i k : ℕ) (hi : i≤k)
    (hT : seededReferenceTape R roots gate k x=seededReferenceTape R roots gate k y) :
    seededReferenceTape R roots gate i x=seededReferenceTape R roots gate i y := by
  let A := seededReferenceFIFO R
  let s := seededReferenceStart roots
  let m := seededReferenceTime R roots gate x i
  let n := seededReferenceTime R roots gate x k
  have hm : m≤n := seededReferenceTime_mono R roots gate x hi
  have hh : A.readTrace x n s=A.readTrace y n s := (seededReferenceTape_fiber R roots gate k x y).mp hT
  apply (seededReferenceTape_fiber R roots gate i x y).mpr
  exact (A.trace_fiber_iff y x m s).mpr (fun e b hb=>
    ((A.trace_fiber_iff y x n s).mp hh) e b (A.readTrace_mem_mono y s hm _ hb))

omit [Fintype V] in
theorem seeded_reference_output_observable (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (W i : ℕ) (x y : Finset V→Bool)
    (hT : seededReferenceTape R roots gate (i+1) x=seededReferenceTape R roots gate (i+1) y) :
    seededReferenceCountStep R roots gate W i x=seededReferenceCountStep R roots gate W i y := by
  let s := seededReferenceState R roots gate x i
  have hs : s=seededReferenceState R roots gate y i := seededReferenceState_known R roots gate i x y
    (seeded_reference_tape_truncate R roots gate x y i (i+1) i.le_succ hT)
  have ht := seededReferenceState_known R roots gate (i+1) x y hT
  unfold seededReferenceCountStep
  rw [←hs]
  change (if gate s then physicalReferenceIntegerCount R W s x else none)=
    (if gate s then physicalReferenceIntegerCount R W s y else none)
  by_cases hg : gate s
  · simp only [ite_eq_left hg]
    cases hQ : s.queue with
    | nil => simp [physicalReferenceIntegerCount,hQ]
    | cons v Q =>
      let X := ((R\s.found).filter (fun u=>x {v,u}=true)).card
      let Y := ((R\s.found).filter (fun u=>y {v,u}=true)).card
      have hx := (seededReference_count_pop R roots hRoots hND gate x i v Q hg hQ).1
      have hy := (seededReference_count_pop R roots hRoots hND gate y i v Q (hs ▸ hg) (hs ▸ hQ)).1
      change (seededReferenceState R roots gate x (i+1)).found.card=s.found.card+X at hx
      rw [←hs] at hy
      change (seededReferenceState R roots gate y (i+1)).found.card=s.found.card+Y at hy
      rw [ht,hy] at hx
      have he : X=Y := (Nat.add_left_cancel hx).symm
      simp only [physicalReferenceIntegerCount,hQ,List.head?_cons,Option.map_some]
      apply congrArg some
      apply Fin.ext
      exact congrArg (min (W+2)) he
  · simp only [ite_eq_right hg]

omit [Fintype V] in
theorem seeded_reference_history_observable (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (W i : ℕ) (x y : Finset V→Bool)
    (hT : seededReferenceTape R roots gate i x=seededReferenceTape R roots gate i y) :
    referenceGraphHistory (seededReferenceCountStep R roots gate W) i x=
      referenceGraphHistory (seededReferenceCountStep R roots gate W) i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [referenceGraphHistory,seeded_reference_output_observable R roots hRoots hND gate W i x y hT,
      ih (seeded_reference_tape_truncate R roots gate x y i (i+1) i.le_succ hT)]

omit [Fintype V] in
theorem seeded_reference_visible_kernel_physical (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W : ℕ) (hW : R.card≤W+2)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) (x : Finset V→Bool) (i : ℕ) :
    let g := seededReferenceCapGate (V:=V) T
    let s := seededReferenceState R roots g x i
    let h := referenceGraphHistory (seededReferenceCountStep R roots g W) i x
    seededReferenceCountKernel R g W q hq hq1 s=seededReferenceVisibleKernel R.card roots.length T W q hq hq1 h := by
  dsimp only
  let g := seededReferenceCapGate (V:=V) T
  let s := seededReferenceState R roots g x i
  let h := referenceGraphHistory (seededReferenceCountStep R roots g W) i x
  obtain ⟨hK,hQ⟩ := seededReference_count_calendar R roots hRoots hND T W hW x i
  change seededReferenceKnown roots.length W h=s.found.card at hK
  change s.found.card≤T→forestPlantedVisibleWidth roots.length W h=s.queue.length at hQ
  have hSub := (seededReferenceState_clean R roots hRoots hND g x i).found
  change s.found⊆R at hSub
  change seededReferenceCountKernel R g W q hq hq1 s=seededReferenceVisibleKernel R.card roots.length T W q hq hq1 h
  unfold seededReferenceCountKernel seededReferenceVisibleKernel
  rw [hK]
  by_cases hG : g s
  · have hh := hQ hG
    rw [ite_eq_left hG,hh]
    have hr : s.found.card≤T := hG
    simp only [hr,true_and]
    cases hq' : s.queue with
    | nil =>
      simp only [hq',List.length_nil,ne_eq,not_true_eq_false,ite_false,physicalReferenceCountKernel]
      exact eqLaw_of_mass _ _ (by funext z; cases z <;> simp [dummy,mapLaw,pushMass,nilLaw])
    | cons v L =>
      simp only [hq',List.length_cons,Nat.succ_ne_zero,ne_eq,not_false_eq_true,ite_true,
        physicalReferenceCountKernel,card_sdiff_of_subset hSub]
  · have hh : ¬s.found.card≤T := hG
    simp only [ite_eq_right hG,hh,false_and,ite_false]
    exact eqLaw_of_mass _ _ (by funext z; cases z <;> simp [dummy,mapLaw,pushMass,nilLaw])

theorem seeded_reference_true_count_path
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W n : ℕ) (hW : R.card≤W+2) (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    mapLaw (bitField (E:=Finset V) q hq.le hq1.le)
      (referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) n 0)=
      pathLaw (seededReferenceVisibleKernel R.card roots.length T W q hq.le hq1.le) [] n := by
  apply bounded_physical_graph_path_assembly
  intro i hi h a
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let gate := seededReferenceCapGate (V:=V) T
  let O := seededReferenceCountStep R roots gate W
  let Z := seededReferenceTape R roots gate i
  let L := seededReferenceVisibleKernel R.card roots.length T W q hq.le hq1.le
  let vis (z : ℕ×List (Finset V×Bool)) : List (IntegerAction W) :=
    if hz : ∃ x,Z x=z then referenceGraphHistory O i (Classical.choose hz) else []
  have hv (x : Finset V→Bool) : vis (Z x)=referenceGraphHistory O i x := by
    have hz : ∃ y,Z y=Z x := ⟨x,rfl⟩
    rw [show vis (Z x)=referenceGraphHistory O i (Classical.choose hz) by simp only [vis,dite_eq_left hz]]
    exact seeded_reference_history_observable R roots hRoots hND gate W i _ x (Classical.choose_spec hz)
  have hf (z : ℕ×List (Finset V×Bool)) (D : IntegerAction W→Prop) :
      eventProb p (fun x=>Z x=z ∧ D (O i x))=eventProb p (fun x=>Z x=z)*eventProb (L (vis z)) D := by
    by_cases hz : ∃ x,Z x=z
    · obtain ⟨x,rfl⟩ := hz
      have hk := seeded_reference_visible_kernel_physical R roots hRoots hND T W hW q hq.le hq1.le x i
      dsimp only at hk
      change seededReferenceCountKernel R gate W q hq.le hq1.le (seededReferenceState R roots gate x i)=L (referenceGraphHistory O i x) at hk
      rw [hv,←hk]
      exact seeded_reference_count_given_tape R roots hRoots hND gate W i q hq hq1 x D
    · have hL : (fun x=>Z x=z ∧ D (O i x))=(fun _=>False) := by
        funext x
        simp [show Z x≠z from fun he=>hz ⟨x,he⟩]
      have hR : (fun x=>Z x=z)=(fun _=>False) := by
        funext x
        simp [show Z x≠z from fun he=>hz ⟨x,he⟩]
      rw [hL,hR]
      simp [eventProb]
  have HH := reference_visible_coarsen_exact p Z vis (O i) L hf h (·=a)
  rw [reference_event_atom] at HH
  simpa only [hv] using HH

#print axioms seeded_reference_true_count_path
end
end JSP960.CriticalQuery.FixedSample
