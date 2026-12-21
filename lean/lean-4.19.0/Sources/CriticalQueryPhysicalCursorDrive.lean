module

public import CriticalQueryCanonicalBinnedDrive
public import CriticalQueryActualCoarseCaps
@[expose] public section

/-! The pre-read cursor is the true sample chronology, not just equal
in its marginal birth law. The same old population supplies the signed
drift bound for all of the short active intervals. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem canonical_cursor_is_path_read (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n) (i : Fin n) :
    canonicalAt G (canonicalHistory G T hs) (pathPayloads n tr) i.val =
      canonicalHistory G T (pathReadAt n hs tr i).1 := by
  induction n generalizing hs with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simpa only [Fin.val_succ,pathPayloads,canonicalAt,pathReadAt,Fin.cases_succ,canonicalHistory]
        using ih (tr.1::hs) tr.2 j

omit [Fintype V] in
theorem sample_chronology_with_pre_read_and_observations (G : SimpleGraph V) [DecidableRel G.Adj]
    (P S : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ)
    (tr : Path (Arrival (V:=V)) n) (obs : List (Observation V))
    (hSame : obs.map fifoArrival=pathPayloads n tr)
    (hAnno : AlignedCursor G S (initCanonical P r hr) obs) :
    let T := initCanonical P r hr
    ∃ C : TrueChronology G P S n,
      (∀ i : Fin n,
        let U := canonicalHistory G T (pathReadAt n [] tr i).1
        C.state i.val=U.state ∧ U.quota=(S∩U.state.unseen).card ∧ C.obs i.val=observedAt obs i.val) := by
  dsimp only
  let T := initCanonical P r hr
  have hL : obs.length=n := by rw [←List.length_map fifoArrival,hSame,pathPayloads_length_at]
  let cursor := canonicalAt G T (pathPayloads n tr)
  let C : TrueChronology G P S n :=
    { state := fun i=>(cursor i).state
      obs := observedAt obs
      initial := by simp [cursor,canonicalAt,T,initCanonical]
      transitions := fun i hi=>by
        have h := (hAnno i (hL ▸ hi)).2
        simpa only [hSame] using h }
  refine ⟨C,fun i=>?_⟩
  have h := (hAnno i.val (hL ▸ i.isLt)).1
  have he : canonicalAt G T (pathPayloads n tr) i.val = canonicalHistory G T (pathReadAt n [] tr i).1 :=
    canonical_cursor_is_path_read G T n [] tr i
  constructor
  · exact congrArg CanonicalCursor.state he
  · refine ⟨?_,rfl⟩
    change (canonicalAt G T (obs.map fifoArrival) i.val).quota =
        (S∩(canonicalAt G T (obs.map fifoArrival) i.val).state.unseen).card at h
    rwa [hSame,he] at h


omit [Fintype V] in
theorem sample_chronology_with_exact_pre_read_cursor (G : SimpleGraph V) [DecidableRel G.Adj]
    (P S : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ)
    (tr : Path (Arrival (V:=V)) n) (obs : List (Observation V))
    (hSame : obs.map fifoArrival=pathPayloads n tr)
    (hAnno : AlignedCursor G S (initCanonical P r hr) obs) :
    let T := initCanonical P r hr
    ∃ C : TrueChronology G P S n,
      (∀ i : Fin n,
        let U := canonicalHistory G T (pathReadAt n [] tr i).1
        C.state i.val=U.state ∧ U.quota=(S∩U.state.unseen).card) := by
  obtain ⟨C,h⟩ := sample_chronology_with_pre_read_and_observations G P S r hr n tr obs hSame hAnno
  exact ⟨C,fun i=>⟨(h i).1,(h i).2.1⟩⟩

omit [Fintype V] in
theorem canonical_host_pop_head (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S : Finset V} {n : ℕ} (C : TrueChronology G P S n)
    (U : CanonicalCursor V) (i : Fin n) (hSame : C.state i.val=U.state)
    (x : V) (old : List V) (hQ : U.state.queue.current=x::old) :
    i.val∈C.popIndices ∧ C.parent x i.val=x := by
  have hh : active (C.state i.val).queue=x::(old++U.state.queue.next) := by
    rw [hSame]
    simp only [active,hQ,List.cons_append]
  exact ⟨mem_filter.mpr ⟨mem_range.mpr i.isLt,by simp [hh]⟩,by simp [TrueChronology.parent,hh]⟩

variable [Nonempty V]

theorem canonical_signed_cursor_drift_from_true_sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {n : ℕ} (C : TrueChronology G univ S n)
    (U : CanonicalCursor V) (i : Fin n) (hSame : C.state i.val=U.state)
    (p b B M d Δ q0 : ℝ) (hb : 0≤b) (hB0 : 0≤B) (hM : 0≤M) (hd : 0≤d)
    (hDeg : ∀ x,degreeReal G x≤Δ) (hSample : ∀ x,((hostHits G x S).card:ℝ)≤M)
    (hCodegree : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hQ : (U.quota:ℝ)/U.state.unseen.card≤q0)
    (hDQ : |(U.quota:ℝ)/U.state.unseen.card-p|≤d) :
    signedCursorDrift G U p b≤(d*Δ+q0*((n:ℝ)*B+M))*b := by
  have hQ0 : 0≤q0 := (by positivity : (0:ℝ)≤(U.quota:ℝ)/U.state.unseen.card).trans hQ
  cases h : U.state.queue.current with
  | nil =>
    let x : V := Classical.choice inferInstance
    have hΔ : 0≤Δ := (Nat.cast_nonneg _ : 0≤degreeReal G x).trans (hDeg x)
    simpa only [signedCursorDrift,h] using
      (show 0≤(d*Δ+q0*((n:ℝ)*B+M))*b by positivity)
  | cons x old =>
    obtain ⟨hi,hParent⟩ := canonical_host_pop_head G C U i hSame x old h
    have hSample' : ((hostHits G (C.parent x i.val) S).card:ℝ)≤M := by
      rw [hParent]; exact hSample x
    have hLoss := true_missing_candidate_cap C (subset_univ _) x i.val hi B M hCodegree hB0 hSample'
    rw [hParent,hSame] at hLoss
    have hΔ : 0≤Δ := (Nat.cast_nonneg _ : 0≤degreeReal G x).trans (hDeg x)
    simp only [signedCursorDrift,h]
    apply mul_le_mul_of_nonneg_right _ hb
    apply add_le_add
    · exact mul_le_mul hDQ (hDeg x) (Nat.cast_nonneg _) hd
    · exact mul_le_mul hQ hLoss (by positivity) hQ0

#print axioms sample_chronology_with_pre_read_and_observations
#print axioms sample_chronology_with_exact_pre_read_cursor
#print axioms canonical_signed_cursor_drift_from_true_sample
end
end JSP960.CriticalQuery.FixedSample
