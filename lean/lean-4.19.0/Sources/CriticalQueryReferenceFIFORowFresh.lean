module

public import CriticalQueryReferenceFIFOPositive
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def RefFIFORowReached (s : RefFIFOState V) (v : V) : Prop :=
  v∈s.processed ∨ ∃ todo,s.scan=some (v,todo)

set_option maxHeartbeats 1600000 in
theorem refFIFOUpdate_rowReached (R : Finset V) (roots : List V) (cap : ℕ)
    (s : RefFIFOState V) (b : Bool) (v : V) :
    RefFIFORowReached s v → RefFIFORowReached (refFIFOUpdate R roots cap s b) v := by
  by_cases hCap : s.found.card≥cap
  · simp [refFIFOUpdate,hCap]
  cases hT : s.scan with
  | none =>
    cases hQ : s.queue with
    | nil =>
      cases hR : roots.find? (fun v => decide (v∈R∧v∉s.found)) <;>
        simp only [RefFIFORowReached,refFIFOUpdate,hCap,ite_false,hT,hQ,hR] <;> simp
    | cons w W =>
      simp [RefFIFORowReached,refFIFOUpdate,hCap,hT,hQ]
      exact Or.inl
  | some t =>
    obtain ⟨w,W⟩ := t
    cases W with
    | nil =>
      simp [RefFIFORowReached,refFIFOUpdate,hCap,hT,List.nil_eq]
      tauto
    | cons u U =>
      simp only [RefFIFORowReached,refFIFOUpdate,hCap,ite_false,hT]
      split <;> simp

theorem refFIFOQuery_is_reached (R : Finset V) (roots : List V) (cap : ℕ)
    (s : RefFIFOState V) (e : Finset V) (h : (referenceFIFO R roots cap).query s=some e) :
    ∃ v∈e,RefFIFORowReached s v := by
  change refFIFOQuery cap s=some e at h
  by_cases hCap : s.found.card≥cap
  · simp [refFIFOQuery,hCap] at h
  cases hS : s.scan with
  | none => simp [refFIFOQuery,hCap,hS] at h
  | some t =>
    obtain ⟨v,L⟩ := t
    cases L with
    | nil => simp [refFIFOQuery,hCap,hS] at h
    | cons u U =>
      by_cases hv : v∈s.found
      · simp [refFIFOQuery,hCap,hS,hv] at h
        subst e
        exact ⟨v,mem_insert_self ..,Or.inr ⟨_,hS⟩⟩
      · simp [refFIFOQuery,hCap,hS,hv] at h

theorem referenceFIFO_run_rowReached (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (v : V) (hv : RefFIFORowReached s v) :
    RefFIFORowReached ((referenceFIFO R roots cap).run x n s) v := by
  induction n generalizing s with
  | zero => exact hv
  | succ n ih =>
    exact ih _ (refFIFOUpdate_rowReached R roots cap s _ v hv)

theorem referenceFIFO_every_read_has_reached_endpoint (R : Finset V) (roots : List V)
    (cap n : ℕ) (x : Finset V→Bool) (s : RefFIFOState V) (e : Finset V) (b : Bool)
    (h : (e,b)∈(referenceFIFO R roots cap).readTrace x n s) :
    ∃ v∈e,RefFIFORowReached ((referenceFIFO R roots cap).run x n s) v := by
  let F := referenceFIFO R roots cap
  induction n generalizing s with
  | zero => simp [AnchoredExposure.readTrace] at h
  | succ n ih =>
    change (e,b)∈F.readTrace x (n+1) s at h
    cases hQ : F.query s with
    | none =>
      exact ih (F.next x s) (by simpa only [AnchoredExposure.readTrace,hQ,Option.elim] using h)
    | some j =>
      simp only [AnchoredExposure.readTrace,hQ,Option.elim,List.mem_cons] at h
      rcases h with he|ht
      · have hE : e=j := congrArg Prod.fst he
        subst e
        obtain ⟨v,hv,hr⟩ := refFIFOQuery_is_reached R roots cap s j hQ
        exact ⟨v,hv,referenceFIFO_run_rowReached R roots cap (n+1) x s v hr⟩
      · exact ih (F.next x s) ht

variable [Fintype V]

/-- At a row boundary (the queue itself need not be empty), every
coordinate with two unprocessed endpoints is still fresh in ER.
This includes the complete prospective row from the queued center
to all as-yet unseen vertices. -/
theorem reference_fifo_pending_row_product (R : Finset V) (roots : List V) (cap n : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool) (U : Finset (Finset V)) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let P := (univ : Finset (Finset V))\U
    let p := bitField (E:=Finset V) q hp.le hq.le
    let T := F.readTrace x n refFIFOStart
    t.scan=none → (∀ e∈U,Disjoint e t.processed) →
    ∀ B : ({e // e∉P}→Bool)→Prop,
      eventProb p (fun y => F.readTrace y n refFIFOStart=T∧B (fun e => y e.val)) /
        eventProb p (fun y => F.readTrace y n refFIFOStart=T) =
        eventProb (bitField (E:={e // e∉P}) q hp.le hq.le) B := by
  dsimp only
  intro hS hU B
  let F := referenceFIFO R roots cap
  have hAll : ∀ e b,(e,b)∈F.readTrace x n refFIFOStart→e∈(univ : Finset (Finset V))\U := by
    intro e b he
    refine mem_sdiff.mpr ⟨mem_univ _,fun hUe => ?_⟩
    obtain ⟨v,hve,hr⟩ := referenceFIFO_every_read_has_reached_endpoint R roots cap n x refFIFOStart e b he
    change v∈(F.run x n refFIFOStart).processed ∨ ∃ todo,(F.run x n refFIFOStart).scan=some (v,todo) at hr
    have hPv : v∈(F.run x n refFIFOStart).processed := by
      rcases hr with h|⟨_,h⟩
      · exact h
      · rw [hS] at h; simp at h
    exact disjoint_left.mp (hU e hUe) hve hPv
  refine reference_trace_remainder_conditional F x refFIFOStart n (univ\U) hAll q hp.le hq.le B ?_
  exact eventProb_of_positive_atom _ _ x rfl (er_bit_atom_positive hp hq x)

end
end JSP960.CriticalQuery.Reference
