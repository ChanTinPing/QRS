module

public import CriticalQueryReferenceFIFORowFresh
public import CriticalQueryReferenceTraceRemainder
public import CriticalQueryReferenceFIFOPositive
public import CriticalQueryReferenceFIFORowReadout
@[expose] public section
namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def refBirthOnlyQuery (cap : ℕ) (s : RefFIFOState V) : Option (Finset V) :=
  if s.found.card≥cap then none else
  match s.scan with
  | some (v,u::_) => if v∈s.found ∧ u∉s.found then some {v,u} else none
  | _ => none

theorem ref_birth_query_ref (cap : ℕ) (s : RefFIFOState V) (e : Finset V)
    (h : refBirthOnlyQuery cap s=some e) :
    refFIFOQuery cap s=some e ∧ ¬e⊆s.found := by
  unfold refBirthOnlyQuery at h
  split at h
  · simp at h
  · rename_i hCap
    split at h
    · rename_i v u t hScan
      split at h
      · rename_i hA
        have he := Option.some.inj h
        subst e
        exact ⟨by simp [refFIFOQuery,hCap,hScan,hA.1],fun hh=>hA.2 (hh (mem_insert_of_mem (mem_singleton_self _)))⟩
      · simp at h
    · simp at h

def referenceBirthOnlyFIFO (R : Finset V) (roots : List V) (cap : ℕ) :
    AnchoredExposure V (Finset V) (RefFIFOState V) where
  discovered := RefFIFOState.found
  vertices := id
  query := refBirthOnlyQuery cap
  update := refFIFOUpdate R roots cap
  anchored := fun s e h=>refFIFOQuery_anchored cap s e (ref_birth_query_ref cap s e h).1
  monotone := refFIFOUpdate_discovered_mono R roots cap

theorem reference_birth_next_eq (R : Finset V) (roots : List V) (cap : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) :
    (referenceBirthOnlyFIFO R roots cap).next x s=(referenceFIFO R roots cap).next x s := by
  unfold AnchoredExposure.next
  dsimp only [referenceBirthOnlyFIFO,referenceFIFO]
  by_cases hc : cap≤s.found.card
  · simp [refBirthOnlyQuery,refFIFOQuery,hc]
  · cases hs : s.scan with
    | none => simp [refBirthOnlyQuery,refFIFOQuery,hc,hs]
    | some z =>
      rcases z with ⟨v,l⟩
      cases l with
      | nil => simp [refBirthOnlyQuery,refFIFOQuery,hc,hs]
      | cons u l =>
        by_cases hv : v∈s.found <;> by_cases hu : u∈s.found <;>
          simp [refBirthOnlyQuery,refFIFOQuery,hs,refFIFOUpdate,hc,hv,hu]

theorem reference_birth_run_eq (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) :
    (referenceBirthOnlyFIFO R roots cap).run x n s=(referenceFIFO R roots cap).run x n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [AnchoredExposure.run,AnchoredExposure.run,reference_birth_next_eq,ih]

theorem reference_birth_trace_in_ref (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (e : Finset V) (b : Bool)
    (h : (e,b)∈(referenceBirthOnlyFIFO R roots cap).readTrace x n s) :
    (e,b)∈(referenceFIFO R roots cap).readTrace x n s := by
  induction n generalizing s with
  | zero => simp [AnchoredExposure.readTrace] at h
  | succ n ih =>
    let A := referenceBirthOnlyFIFO R roots cap
    let F := referenceFIFO R roots cap
    change (e,b)∈A.readTrace x (n+1) s at h
    change (e,b)∈F.readTrace x (n+1) s
    have hNext : A.next x s=F.next x s := reference_birth_next_eq R roots cap x s
    cases hq : A.query s with
    | none =>
      have hh : (e,b)∈F.readTrace x n (F.next x s) := ih _ (by
        simpa only [AnchoredExposure.readTrace,hq,Option.elim,hNext] using h)
      cases hF : F.query s with
      | none => simpa only [AnchoredExposure.readTrace,hF,Option.elim] using hh
      | some j =>
        simp only [AnchoredExposure.readTrace,hF,Option.elim,List.mem_cons]
        exact Or.inr hh
    | some j =>
      have hF : F.query s=some j := (ref_birth_query_ref cap s j hq).1
      simp only [AnchoredExposure.readTrace,hq,hF,Option.elim,List.mem_cons,hNext] at h ⊢
      exact h.elim Or.inl (fun h'=>Or.inr (ih _ h'))

lemma reference_birth_never_reads_found (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (e : Finset V) (b : Bool)
    (he : e⊆s.found) :
    (e,b)∉(referenceBirthOnlyFIFO R roots cap).readTrace x n s := by
  let A := referenceBirthOnlyFIFO R roots cap
  induction n generalizing s with
  | zero => simp [AnchoredExposure.readTrace]
  | succ n ih =>
    have hMon : e⊆(A.next x s).found :=
      he.trans (refFIFOUpdate_discovered_mono R roots cap s _)
    change (e,b)∉A.readTrace x (n+1) s
    cases hQ : A.query s with
    | none => simpa only [AnchoredExposure.readTrace,hQ,Option.elim] using ih _ hMon
    | some j =>
      simp only [AnchoredExposure.readTrace,hQ,Option.elim,List.mem_cons]
      intro h
      rcases h with h|h
      · have heq : e=j := congrArg Prod.fst h
        subst e
        exact (ref_birth_query_ref cap s j hQ).2 he
      · exact ih _ hMon h

theorem reference_trace_append_runs {E State : Type*} (F : AnchoredExposure V E State)
    (x : E→Bool) (s : State) (m n : ℕ) :
    F.readTrace x (m+n) s=F.readTrace x m s++F.readTrace x n (F.run x m s) := by
  induction m generalizing s with
  | zero => simp [AnchoredExposure.readTrace,AnchoredExposure.run]
  | succ m ih =>
    rw [Nat.succ_add]
    cases h : F.query s <;> simp [AnchoredExposure.readTrace,AnchoredExposure.run,h,ih]

/-- An old-active/newborn slot, or a sibling slot, is genuinely unread
through the entire birth-only trace. At the time the later label
arrives both endpoints are unprocessed and neither is the parent. -/
theorem reference_birth_calendar_edge_unread
    (R : Finset V) (roots : List V) (cap n m : ℕ) (hm : m<n) (x : Finset V→Bool)
    (e : Finset V) (b : Bool)
    (hBefore : ∀ v∈e,¬RefFIFORowReached ((referenceFIFO R roots cap).run x m refFIFOStart) v)
    (hAfter : e⊆((referenceFIFO R roots cap).run x (m+1) refFIFOStart).found) :
    (e,b)∉(referenceBirthOnlyFIFO R roots cap).readTrace x n refFIFOStart := by
  let A := referenceBirthOnlyFIFO R roots cap
  let F := referenceFIFO R roots cap
  let s := A.run x m refFIFOStart
  have hBefore' : ∀ v∈e,¬RefFIFORowReached (F.run x m refFIFOStart) v := hBefore
  have hEarlier : (e,b)∉A.readTrace x m refFIFOStart := by
    intro h
    obtain ⟨v,hv,hr⟩:=referenceFIFO_every_read_has_reached_endpoint R roots cap m x refFIFOStart e b
      (reference_birth_trace_in_ref R roots cap m x refFIFOStart e b h)
    exact hBefore' v hv hr
  have hQ : A.query s≠some e := by
    intro h
    obtain ⟨v,hv,hr⟩ := refFIFOQuery_is_reached R roots cap s e (ref_birth_query_ref cap s e h).1
    have hs : s=F.run x m refFIFOStart := reference_birth_run_eq R roots cap m x refFIFOStart
    exact hBefore' v hv (hs ▸ hr)
  have hA (N : ℕ) (s : RefFIFOState V) : A.run x (N+1) s=A.next x (A.run x N s) := by
    induction N generalizing s with
    | zero => rfl
    | succ N ih =>
      change A.run x (N+1) (A.next x s)=A.next x (A.run x N (A.next x s))
      exact ih _
  have hStay : e⊆(A.next x s).found := by
    rw [show A.next x s=A.run x (m+1) refFIFOStart from (hA m _).symm,
      show A.run x (m+1) refFIFOStart=F.run x (m+1) refFIFOStart from
        reference_birth_run_eq R roots cap (m+1) x refFIFOStart]
    exact hAfter
  have hn : n=m+(n-m-1+1) := by omega
  rw [hn,reference_trace_append_runs]
  intro h
  rcases List.mem_append.mp h with h|h
  · exact hEarlier h
  · change (e,b)∈A.readTrace x ((n-m-1)+1) s at h
    cases hQ' : A.query s with
    | none =>
      exact reference_birth_never_reads_found R roots cap _ x _ e b hStay (by
        simpa only [AnchoredExposure.readTrace,hQ',Option.elim] using h)
    | some j =>
      simp only [AnchoredExposure.readTrace,hQ',Option.elim,List.mem_cons] at h
      rcases h with h|h
      · exact hQ (hQ'.trans (congrArg some (show j=e from (congrArg Prod.fst h : e=j).symm)))
      · exact reference_birth_never_reads_found R roots cap _ x _ e b hStay h

/-- One product Bernoulli array for *all* nonbirth marked coordinates
on a fixed complete birth trace, not one unconditioned product per
step. Geometry enters only through the deterministic birth times. -/
theorem reference_birth_calendar_exact_iid [Fintype V]
    {I : Type*} [Fintype I] [DecidableEq I]
    (R : Finset V) (roots : List V) (cap n : ℕ) (x : Finset V→Bool)
    (mark : I→Finset V) (hInj : Function.Injective mark)
    (hM : ∀ i,∃ m<n,
      (∀ v∈mark i, ¬RefFIFORowReached ((referenceFIFO R roots cap).run x m refFIFOStart) v) ∧
      mark i⊆((referenceFIFO R roots cap).run x (m+1) refFIFOStart).found)
    (q : ℝ) (hp : 0<q) (hq : q<1) (E : (I→Bool)→Prop) :
    let A := referenceBirthOnlyFIFO R roots cap
    let p := bitField (E:=Finset V) q hp.le hq.le
    let Z (y : Finset V→Bool) := A.readTrace y n refFIFOStart=A.readTrace x n refFIFOStart
    eventProb p (fun y=>Z y ∧ E (y∘mark))/eventProb p Z =
      eventProb (bitField (E:=I) q hp.le hq.le) E := by
  classical
  dsimp only
  let A := referenceBirthOnlyFIFO R roots cap
  let P := (univ : Finset (Finset V))\univ.image mark
  let Z (y : Finset V→Bool) := A.readTrace y n refFIFOStart=A.readTrace x n refFIFOStart
  have hAll : ∀ e b,(e,b)∈A.readTrace x n refFIFOStart→e∈P := by
    intro e b hb
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    subst e
    obtain ⟨m,hm,hBefore,hAfter⟩ := hM i
    exact reference_birth_calendar_edge_unread R roots cap n m hm x (mark i) b hBefore hAfter hb
  let f (i : I) : {e // e∉P} := ⟨mark i,fun h=>(mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))⟩
  let iso : I≃{e // e∉P} := Equiv.ofBijective f ⟨
    fun i j he=>hInj (congrArg Subtype.val he),fun a=>by
      have ha : a.val∈univ.image mark := by
        by_cases hn : a.val∈univ.image mark
        · exact hn
        · exact False.elim (a.prop (mem_sdiff.mpr ⟨mem_univ _,hn⟩))
      obtain ⟨i,_,he⟩ := mem_image.mp ha
      exact ⟨i,Subtype.ext he⟩⟩
  let J (y : {e // e∉P}→Bool) := E (y∘iso)
  have hPos : 0<eventProb (bitField (E:=Finset V) q hp.le hq.le) Z :=
    eventProb_of_positive_atom _ _ x rfl (er_bit_atom_positive hp hq x)
  have hRem := reference_trace_remainder_conditional A x refFIFOStart n P hAll q hp.le hq.le J hPos
  exact hRem.trans (reference_bitfield_reindex iso q hp.le hq.le E)

/-- Constant conditional kernels survive arbitrary coarsening of the
fine trace, including fixing the entire visible integer calendar. -/
theorem reference_trace_coarsen_constant {X T : Type*} [Fintype X] [DecidableEq T]
    (p : FiniteLaw X) (τ : X→T) (G : T→Prop) (E : X→Prop) (c : ℝ)
    (hFiber : ∀ x,G (τ x) →
      eventProb p (fun y=>τ y=τ x ∧ E y)=c*eventProb p (fun y=>τ y=τ x)) :
    eventProb p (fun x=>G (τ x)∧E x)=c*eventProb p (fun x=>G (τ x)) := by
  classical
  let U : Finset T := univ.image τ
  have hSplit (A : X→Prop) :
      eventProb p (fun x=>G (τ x)∧A x)=
        ∑ t∈U,if G t then eventProb p (fun x=>τ x=t∧A x) else 0 := by
    let f (x : X) := if G (τ x)∧A x then p.mass x else (0:ℝ)
    have hf : eventProb p (fun x=>G (τ x)∧A x)=∑ x,f x := by
      unfold eventProb
      exact sum_congr rfl (fun x _=>by by_cases h : G (τ x)∧A x <;> simp [f,h])
    rw [hf]
    refine (sum_fiberwise_of_maps_to (fun x (_ : x∈(univ:Finset X))=>
      (mem_image_of_mem τ (mem_univ x):τ x∈U)) f).symm.trans ?_
    unfold eventProb f
    apply sum_congr rfl
    intro t _
    rw [sum_filter]
    by_cases h : G t
    · rw [ite_eq_left h]
      exact sum_congr rfl (fun x _=>by by_cases he : τ x=t <;> simp [he,h])
    · rw [ite_eq_right h]
      exact (sum_eq_zero (fun x _=>by by_cases he : τ x=t <;> simp [he,h]))
  have hMass : (eventProb p (fun x=>G (τ x)))=
      ∑ t∈U,if G t then eventProb p (fun x=>τ x=t) else 0 := by
    simpa only [and_true] using (hSplit (fun _=>True))
  rw [hSplit E,hMass,mul_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨x,_,hx⟩ := mem_image.mp ht
  subst t
  by_cases h : G (τ x)
  · simp only [h,ite_true,hFiber x h]
  · simp [h]

/-- Joint independent exact marks after conditioning on any birth-tape
measurable integer calendar. The assigned physical pairs may depend on
the entire birth tape, but their rank indices are fixed on the chosen
calendar and every marked coordinate is certified nonbirth. -/
theorem reference_birth_calendar_coarsened_iid [Fintype V]
    {I : Type*} [Fintype I] [DecidableEq I]
    (R : Finset V) (roots : List V) (cap n : ℕ)
    (mark : List (Finset V×Bool)→I→Finset V)
    (calendar : List (Finset V×Bool)→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (E : (I→Bool)→Prop)
    (hMark : let A := referenceBirthOnlyFIFO R roots cap
      ∀ x,let tr := A.readTrace x n refFIFOStart
        calendar tr → Function.Injective (mark tr) ∧
        ∀ i,∃ m<n,
          (∀ v∈mark tr i, ¬RefFIFORowReached ((referenceFIFO R roots cap).run x m refFIFOStart) v) ∧
          mark tr i⊆((referenceFIFO R roots cap).run x (m+1) refFIFOStart).found) :
    let A := referenceBirthOnlyFIFO R roots cap
    let p := bitField (E:=Finset V) q hp.le hq.le
    let τ := fun x=>A.readTrace x n refFIFOStart
    eventProb p (fun x=>calendar (τ x) ∧ E (x∘mark (τ x))) =
      eventProb (bitField (E:=I) q hp.le hq.le) E * eventProb p (fun x=>calendar (τ x)) := by
  classical
  dsimp only
  let A := referenceBirthOnlyFIFO R roots cap
  let τ := fun x=>A.readTrace x n refFIFOStart
  let p := bitField (E:=Finset V) q hp.le hq.le
  let c := eventProb (bitField (E:=I) q hp.le hq.le) E
  change eventProb p (fun x=>calendar (τ x)∧E (x∘mark (τ x)))=
    c*eventProb p (fun x=>calendar (τ x))
  apply reference_trace_coarsen_constant p τ calendar (fun x=>E (x∘mark (τ x))) c
  intro x hx
  obtain ⟨hInj,hM⟩ := hMark x hx
  have hF := reference_birth_calendar_exact_iid R roots cap n x (mark (τ x)) hInj hM q hp hq E
  have hPos : 0<eventProb p (fun y=>τ y=τ x) :=
    eventProb_of_positive_atom p _ x rfl (er_bit_atom_positive hp hq x)
  have he : (fun y=>τ y=τ x∧E (y∘mark (τ y))) =
      (fun y=>τ y=τ x∧E (y∘mark (τ x))) := by
    funext y
    by_cases h : τ y=τ x <;> simp [h]
  rw [he]
  exact (div_eq_iff hPos.ne').mp hF

end
end JSP960.CriticalQuery.Reference

