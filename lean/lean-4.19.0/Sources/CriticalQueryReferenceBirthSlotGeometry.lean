module

public import CriticalQueryReferenceBirthCalendarExact
public import CriticalQueryReferenceFIFORowFinish
@[expose] public section
namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

structure RefFIFOQueueSeparated (s : RefFIFOState V) : Prop where
  procFound : s.processed⊆s.found
  queueFound : ∀ v∈s.queue,v∈s.found
  queueUnreached : ∀ v∈s.queue,¬RefFIFORowReached s v
  queueNodup : s.queue.Nodup
  scanFound : ∀ v L,s.scan=some (v,L)→v∈s.found

omit [DecidableEq V] in
theorem refFIFO_start_queue_separated : RefFIFOQueueSeparated (refFIFOStart : RefFIFOState V) := by
  exact ⟨by simp [refFIFOStart],by simp [refFIFOStart],by simp [refFIFOStart],
    by simp [refFIFOStart],by simp [refFIFOStart]⟩

set_option maxHeartbeats 2000000 in
theorem refFIFOUpdate_queue_separated (R : Finset V) (roots : List V) (cap : ℕ)
    (s : RefFIFOState V) (b : Bool) (h : RefFIFOQueueSeparated s) :
    RefFIFOQueueSeparated (refFIFOUpdate R roots cap s b) := by
  by_cases hc : cap≤s.found.card
  · simpa [refFIFOUpdate,hc] using h
  cases hs : s.scan with
  | none =>
    cases hq : s.queue with
    | nil =>
      cases hr : roots.find? (fun v=>decide (v∈R∧v∉s.found)) with
      | none => simpa only [refFIFOUpdate,hc,ite_false,hs,hq,hr] using h
      | some v =>
        have hv := (of_decide_eq_true (List.find?_some (p:=fun v : V=>decide (v∈R∧v∉s.found)) hr)).2
        simp only [refFIFOUpdate,hc,ite_false,hs,hq,hr]
        refine ⟨h.procFound.trans (subset_insert _ _),by simp,?_ ,by simp,by simp⟩
        intro x hx
        have he : x=v := by simpa using hx
        subst x
        have hn : v∉s.processed := fun hP=>hv (h.procFound hP)
        simpa [RefFIFORowReached] using hn
    | cons v Q =>
      simp only [refFIFOUpdate,hc,ite_false,hs,hq]
      have hn := List.nodup_cons.mp (show (v::Q).Nodup from hq ▸ h.queueNodup)
      refine ⟨h.procFound,fun u hu=>h.queueFound u (hq.symm ▸ List.mem_cons_of_mem _ hu),?_,hn.2,?_⟩
      · intro u hu huR
        have hu' : u∈s.queue := hq.symm ▸ List.mem_cons_of_mem _ hu
        rcases huR with hProc|⟨L,hScan⟩
        · exact h.queueUnreached u hu' (Or.inl hProc)
        · have he : v=u := congrArg Prod.fst (Option.some.inj hScan)
          exact hn.1 (he.symm ▸ hu)
      · intro x W he
        have hEq : v=x := congrArg Prod.fst (Option.some.inj he)
        exact hEq ▸ h.queueFound v (hq.symm ▸ List.mem_cons_self)
  | some t =>
    rcases t with ⟨v,L⟩
    cases L with
    | nil =>
      simp only [refFIFOUpdate,hc,ite_false,hs]
      refine ⟨insert_subset (h.scanFound v [] hs) h.procFound,h.queueFound,?_,h.queueNodup,by simp⟩
      intro u hu hh
      rcases hh with hp|⟨_,he⟩
      · rcases mem_insert.mp hp with he|he
        · subst u
          exact h.queueUnreached v hu (Or.inr ⟨[],hs⟩)
        · exact h.queueUnreached u hu (Or.inl he)
      · simp at he
    | cons u L =>
      simp only [refFIFOUpdate,hc,ite_false,hs]
      by_cases hBirth : b=true∧v∈s.found∧u∉s.found
      · simp only [ite_eq_left hBirth]
        have huQ : u∉s.queue := fun hm=>hBirth.2.2 (h.queueFound u hm)
        refine ⟨h.procFound.trans (subset_insert _ _),?_,?_,?_,?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with hz|hz
          · exact mem_insert_of_mem (h.queueFound z hz)
          · have he : z=u := by simpa using hz
            exact he.symm ▸ mem_insert_self _ _
        · intro z hz hR
          have hR' : z∈s.processed ∨ z=v := by
            rcases hR with hp|⟨_,hh⟩
            · exact Or.inl hp
            · exact Or.inr (congrArg Prod.fst (Option.some.inj hh)).symm
          rcases List.mem_append.mp hz with hz|hz
          · exact h.queueUnreached z hz (hR'.elim Or.inl (fun hv=>Or.inr ⟨u::L,by simpa only [hv] using hs⟩))
          · have he : z=u := by simpa using hz
            subst z
            exact hBirth.2.2 (hR'.elim (fun hp=>h.procFound hp) (fun hv=>hv.symm ▸ hBirth.2.1))
        · refine List.nodup_append.mpr ⟨h.queueNodup, by simp, ?_⟩
          intro a ha b hb he
          have hbu : b = u := by simpa using hb
          exact huQ ((he.trans hbu) ▸ ha)
        · intro z L' hh
          have he : v=z := congrArg Prod.fst (Option.some.inj hh)
          exact he ▸ mem_insert_of_mem hBirth.2.1
      · simp only [ite_eq_right hBirth]
        refine ⟨h.procFound,h.queueFound,?_,h.queueNodup,?_⟩
        · intro z hz hR
          apply h.queueUnreached z hz
          rcases hR with hp|⟨_,hh⟩
          · exact Or.inl hp
          · have he : v=z := congrArg Prod.fst (Option.some.inj hh)
            exact Or.inr ⟨u::L,he ▸ hs⟩
        · intro z L' hh
          have he : v=z := congrArg Prod.fst (Option.some.inj hh)
          exact he ▸ h.scanFound v _ hs

theorem reference_fifo_run_queue_separated (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (hs : RefFIFOQueueSeparated s) :
    RefFIFOQueueSeparated ((referenceFIFO R roots cap).run x n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (refFIFOUpdate_queue_separated R roots cap s _ hs)

theorem reference_birth_old_active_geometry
    (R : Finset V) (roots : List V) (cap m : ℕ) (x : Finset V→Bool) (u v : V) :
    let F := referenceFIFO R roots cap
    let s := F.run x m refFIFOStart
    v∈s.queue → u∉s.found → u∈(F.run x (m+1) refFIFOStart).found →
    (∀ z∈({u,v}:Finset V),¬RefFIFORowReached s z) ∧
      ({u,v}:Finset V)⊆(F.run x (m+1) refFIFOStart).found := by
  dsimp only
  intro hv hu hn
  let F := referenceFIFO R roots cap
  let s := F.run x m refFIFOStart
  have h := reference_fifo_run_queue_separated R roots cap m x refFIFOStart refFIFO_start_queue_separated
  have hU : ¬RefFIFORowReached s u := by
    intro hR
    exact hu (hR.elim (fun hp=>h.procFound hp) (fun ⟨L,hs⟩=>h.scanFound u L hs))
  have hV := h.queueUnreached v hv
  have hM : s.found⊆(F.run x (m+1) refFIFOStart).found := by
    have hs (j : ℕ) (t : RefFIFOState V) : F.run x (j+1) t=F.next x (F.run x j t) := by
      induction j generalizing t with
      | zero => rfl
      | succ j ih => exact ih (F.next x t)
    rw [hs]
    exact refFIFOUpdate_discovered_mono R roots cap s _
  exact ⟨fun z hz=>(mem_insert.mp hz).elim (fun he=>he.symm ▸ hU)
      (fun he=>(mem_singleton.mp he).symm ▸ hV),
    fun z hz=>(mem_insert.mp hz).elim (fun he=>he.symm ▸ hn)
      (fun he=>(mem_singleton.mp he).symm ▸ hM (h.queueFound v hv))⟩

theorem reference_fifo_found_time_mono
    (R : Finset V) (roots : List V) (cap a b : ℕ) (h : a≤b)
    (x : Finset V→Bool) :
    ((referenceFIFO R roots cap).run x a refFIFOStart).found⊆
      ((referenceFIFO R roots cap).run x b refFIFOStart).found := by
  have he : b=a+(b-a) := by omega
  rw [he,reference_run_add]
  exact (referenceFIFO R roots cap).discovered_mono x _ _

/-- A concrete mark slot records (time of the later birth, newborn,
old-active). Monotonicity and the unique old/new orientation give
injectivity of all such physical pairs across the entire calendar. -/
theorem reference_birth_slots_edge_injective {I : Type*}
    (R : Finset V) (roots : List V) (cap : ℕ) (x : Finset V→Bool)
    (slot : I→ℕ×V×V) (hI : Function.Injective slot)
    (hS : let F := referenceFIFO R roots cap
      ∀ i,let t := (slot i).1
          let u := (slot i).2.1
          let v := (slot i).2.2
          v∈(F.run x t refFIFOStart).found ∧ u∉(F.run x t refFIFOStart).found ∧
          u∈(F.run x (t+1) refFIFOStart).found) :
    Function.Injective (fun i=>({(slot i).2.1,(slot i).2.2}:Finset V)) := by
  let F := referenceFIFO R roots cap
  intro i j h
  change ({(slot i).2.1,(slot i).2.2}:Finset V)={(slot j).2.1,(slot j).2.2} at h
  obtain ⟨hiV,hiU,hiN⟩ := hS i
  obtain ⟨hjV,hjU,hjN⟩ := hS j
  have hiB : ({(slot i).2.1,(slot i).2.2}:Finset V)⊆(F.run x ((slot i).1+1) refFIFOStart).found := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ hiN
    · exact (mem_singleton.mp h).symm ▸ reference_fifo_found_time_mono R roots cap
        (slot i).1 ((slot i).1+1) (by omega) x hiV
  have hjB : ({(slot j).2.1,(slot j).2.2}:Finset V)⊆(F.run x ((slot j).1+1) refFIFOStart).found := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ hjN
    · exact (mem_singleton.mp h).symm ▸ reference_fifo_found_time_mono R roots cap
        (slot j).1 ((slot j).1+1) (by omega) x hjV
  have hm (id : I) : (slot id).2.1∈({(slot id).2.1,(slot id).2.2}:Finset V) := mem_insert_self _ _
  have hT : (slot i).1 = (slot j).1 := by
    rcases lt_trichotomy (slot i).1 (slot j).1 with hLt|hEq|hGt
    · exact False.elim (hjU (reference_fifo_found_time_mono R roots cap _ _ (by omega) x
        (hiB (h.symm ▸ hm j))))
    · exact hEq
    · exact False.elim (hiU (reference_fifo_found_time_mono R roots cap _ _ (by omega) x
        (hjB (h ▸ hm i))))
  have hU : (slot i).2.1=(slot j).2.1 := by
    rcases mem_insert.mp (h ▸ hm i) with he|he
    · exact he
    · have he' := mem_singleton.mp he
      exact False.elim (hiU (hT.symm ▸ (he'.symm ▸ hjV)))
  have hV : (slot i).2.2=(slot j).2.2 := by
    have hMem : (slot i).2.2∈({(slot j).2.1,(slot j).2.2}:Finset V) :=
      h ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hMem with he|he
    · exact False.elim (hiU (hU.symm ▸ (he ▸ hiV)))
    · exact mem_singleton.mp he
  exact hI (Prod.ext hT (Prod.ext hU hV))

/-- Concrete older-active or sibling slots now plug into the exact
whole-calendar product without a separate physical-edge injection
premise. Only the trace-to-position decoder needs to identify its
time/newborn/older slot triples with these concrete states. -/
theorem reference_birth_slot_calendar_coarsened [Fintype V]
    {I : Type*} [Fintype I] [DecidableEq I]
    (R : Finset V) (roots : List V) (cap n : ℕ)
    (slot : List (Finset V×Bool)→I→ℕ×V×V)
    (calendar : List (Finset V×Bool)→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (E : (I→Bool)→Prop)
    (hSlot : let A := referenceBirthOnlyFIFO R roots cap
      let F := referenceFIFO R roots cap
      ∀ x,let tr := A.readTrace x n refFIFOStart
        calendar tr → Function.Injective (slot tr) ∧
        ∀ i,let m := (slot tr i).1
            let u := (slot tr i).2.1
            let v := (slot tr i).2.2
            m<n ∧ v∈(F.run x m refFIFOStart).queue ∧ u∉(F.run x m refFIFOStart).found ∧
              u∈(F.run x (m+1) refFIFOStart).found) :
    let A := referenceBirthOnlyFIFO R roots cap
    let p := bitField (E:=Finset V) q hp.le hq.le
    let τ := fun x=>A.readTrace x n refFIFOStart
    let mark (tr : List (Finset V×Bool)) (i : I) : Finset V :=
      {(slot tr i).2.1,(slot tr i).2.2}
    eventProb p (fun x=>calendar (τ x) ∧ E (x∘mark (τ x))) =
      eventProb (bitField (E:=I) q hp.le hq.le) E * eventProb p (fun x=>calendar (τ x)) := by
  let mark (tr : List (Finset V×Bool)) (i : I) : Finset V :=
    {(slot tr i).2.1,(slot tr i).2.2}
  apply reference_birth_calendar_coarsened_iid R roots cap n mark calendar q hp hq E
  intro _A x tr hCal
  obtain ⟨hI,hS⟩ := hSlot x hCal
  refine ⟨reference_birth_slots_edge_injective R roots cap x (slot tr) hI ?_,?_⟩
  · dsimp only
    intro i
    obtain ⟨hm,hv,hu,hn⟩ := hS i
    have hQ := reference_fifo_run_queue_separated R roots cap (slot tr i).1 x refFIFOStart
      refFIFO_start_queue_separated
    exact ⟨hQ.queueFound _ hv,hu,hn⟩
  · intro i
    obtain ⟨hm,hv,hu,hn⟩ := hS i
    refine ⟨(slot tr i).1,hm,?_⟩
    exact reference_birth_old_active_geometry R roots cap _ x _ _ hv hu hn

end
end JSP960.CriticalQuery.Reference

