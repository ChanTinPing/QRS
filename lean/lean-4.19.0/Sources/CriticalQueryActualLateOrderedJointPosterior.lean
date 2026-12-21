module

public import CriticalQueryActualLateOrderedSliceIdentity
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def orderedTrueTape (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) :
    (n : ℕ)→CanonicalCursor V→FiniteLaw (Path (IntegerAction W×OrderedArrival W V) n)
  | 0,_=>nilLaw
  | n+1,T=>join (orderedActualStep G W (canonicalArrival T))
    (fun a=>orderedTrueTape G W n (orderedCanonicalAdvance G W T a.2))

def orderedSampleTape (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (S : Finset V) :
    (n : ℕ)→CanonicalCursor V→FiniteLaw (Path (IntegerAction W×OrderedArrival W V) n)
  | 0,_=>nilLaw
  | n+1,T=>join (trueOrderedSampleRow G W T S)
    (fun a=>orderedSampleTape G W S n (orderedCanonicalAdvance G W T a.2))

omit [Fintype V] in
def orderedForwardCursor (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) :
    (n : ℕ)→CanonicalCursor V→Path (IntegerAction W×OrderedArrival W V) n→CanonicalCursor V
  | 0,T,_=>T
  | n+1,T,w=>orderedForwardCursor G W n (orderedCanonicalAdvance G W T w.1.2) w.2

omit [Fintype V] in
theorem ordered_forward_unseen_subset (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (n : ℕ) (T : CanonicalCursor V) (w : Path (IntegerAction W×OrderedArrival W V) n) :
    (orderedForwardCursor G W n T w).state.unseen⊆T.state.unseen := by
  induction n generalizing T with
  | zero => exact Subset.rfl
  | succ n ih => exact (ih _ w.2).trans (ordered_advance_unseen_subset G T W w.1.2)

omit [Fintype V] in
theorem ordered_forward_equals_fine_cursor (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n) :
    orderedForwardCursor G W n (orderedFineCursor G T W h) w=
      orderedFineCursor G T W (finalHistory n h w) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih (w.1::h) w.2

theorem ordered_true_tape_is_path_law (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) :
    orderedTrueTape G W n (orderedFineCursor G T W h)=pathLaw (orderedTrueKernel G T W) h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change join (orderedTrueKernel G T W h)
      (fun a=>orderedTrueTape G W n (orderedFineCursor G T W (a::h)))=
      join (orderedTrueKernel G T W h) (fun a=>pathLaw (orderedTrueKernel G T W) (a::h) n)
    simp_rw [ih]

theorem ordered_sample_tape_depends_on_unseen (G : SimpleGraph V) [DecidableRel G.Adj]
    (W n : ℕ) (T : CanonicalCursor V) (R S : Finset V) (h : R∩T.state.unseen=S∩T.state.unseen) :
    orderedSampleTape G W R n T=orderedSampleTape G W S n T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    simp only [orderedSampleTape,trueOrderedSampleRow_depends_only_on_unseen G W T R S h]
    congr 1
    funext a
    apply ih
    have ha := ordered_advance_unseen_subset G T W a.2
    let U := (orderedCanonicalAdvance G W T a.2).state.unseen
    change R∩U=S∩U
    calc
      _=(R∩T.state.unseen)∩U := by rw [inter_assoc,inter_eq_right.mpr ha]
      _=(S∩T.state.unseen)∩U := by rw [h]
      _=_ := by rw [inter_assoc,inter_eq_right.mpr ha]

set_option maxHeartbeats 1200000 in
theorem ordered_actual_sample_tape_posterior_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (W n : ℕ) (T : CanonicalCursor V)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hP : 0<(orderedTrueTape G W n T).mass w) (f : Finset V→ℝ) :
    let Te := orderedForwardCursor G W n T w
    sliceMean T.state.unseen T.quota (fun S=>(orderedSampleTape G W S n T).mass w*f (S∩Te.state.unseen))=
      (orderedTrueTape G W n T).mass w*sliceMean Te.state.unseen Te.quota f := by
  classical
  induction n generalizing T with
  | zero =>
    cases w
    simp only [orderedSampleTape,orderedTrueTape,orderedForwardCursor,nilLaw,one_mul]
    apply actual_ordered_sliceMean_congr
    intro S hS
    rw [inter_eq_left.mpr (mem_powersetCard.mp hS).1]
  | succ n ih =>
    obtain ⟨a,w⟩:=w
    let N := orderedCanonicalAdvance G W T a.2
    let E := orderedForwardCursor G W n N w
    let M := orderedActualStep G W (canonicalArrival T)
    let M1 := orderedTrueTape G W n N
    have hAtoms : 0<M.mass a ∧ 0<M1.mass w := by
      change 0<M.mass a*M1.mass w at hP
      exact ⟨pos_of_mul_pos_left hP (M1.nonneg _),pos_of_mul_pos_right hP (M.nonneg _)⟩
    have hN : N.state.unseen⊆T.state.unseen := ordered_advance_unseen_subset G T W a.2
    have hE : E.state.unseen⊆N.state.unseen := ordered_forward_unseen_subset G W n N w
    have hCapN (x : V) : (hostHits G x N.state.unseen).card≤W+2 :=
      (card_le_card (filter_subset_filter _ hN)).trans (hCap x)
    let f1 := fun R=>(orderedSampleTape G W R n N).mass w*f (R∩E.state.unseen)
    have hObj (S : Finset V) : f1 (S∩N.state.unseen)=(orderedSampleTape G W S n N).mass w*f (S∩E.state.unseen) := by
      unfold f1
      rw [ordered_sample_tape_depends_on_unseen G W n N (S∩N.state.unseen) S (by rw [inter_assoc,inter_self])]
      rw [inter_assoc,inter_eq_right.mpr hE]
    change sliceMean T.state.unseen T.quota (fun S=>
      ((trueOrderedSampleRow G W T S).mass a*(orderedSampleTape G W S n N).mass w)*f (S∩E.state.unseen))=
        (M.mass a*M1.mass w)*sliceMean E.state.unseen E.quota f
    calc
      _=sliceMean T.state.unseen T.quota (fun S=>(trueOrderedSampleRow G W T S).mass a*f1 (S∩N.state.unseen)) := by
        apply actual_ordered_sliceMean_congr
        intro S _
        rw [hObj,mul_assoc]
      _=M.mass a*sliceMean N.state.unseen N.quota f1 :=
        ordered_actual_support_atom_slice_identity G T W hCap a hAtoms.1 f1
      _=_ := by rw [show sliceMean N.state.unseen N.quota f1=M1.mass w*sliceMean E.state.unseen E.quota f
            from ih N hCapN w hAtoms.2, mul_assoc]

#print axioms ordered_actual_sample_tape_posterior_mean
end
end JSP960.CriticalQuery.FixedSample

