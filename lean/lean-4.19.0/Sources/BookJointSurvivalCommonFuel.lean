module

public import BookJointSurvivalBannedIncidence
public import BookJointSurvivalCatalog
@[expose] public section

/-! The raw depth bad event controls the actual replay fuel, including
its eager read list, not merely the terminal Boolean. Thus a common
cutoff can be used for every selected assay without paying a depth
choice per paid birth. -/

namespace JSP960.BookJointSurvival.Timeline
open InvocationProgram
variable {O C V : Type*} [LinearOrder V]

def RawReach (get : O → V) (catalog : C → List O) (next : O → C) :
    ℕ → C → V → Prop
  | 0, _, _ => True
  | d+1, c, t => ∃ o ∈ catalog c, get o < t ∧ RawReach get catalog next d (next o) (get o)

theorem rawReach_mono_cut (get : O → V) (catalog : C → List O) (next : O → C)
    (D : ℕ) (c : C) {s t : V} (hst : s ≤ t)
    (h : RawReach get catalog next D c s) : RawReach get catalog next D c t := by
  cases D with
  | zero => trivial
  | succ d =>
    obtain ⟨o,ho,hs,hL⟩ := h
    exact ⟨o,ho,hs.trans_le hst,hL⟩

theorem rawReach_encodes_ordered {K : Type*} (get : K → V) (kind : O → K)
    (catalog : C → List O) (next : O → C) (D : ℕ) (c : C) (t : V)
    (h : RawReach (get ∘ kind) catalog next D c t) :
    ∃ walk, walk.length = D ∧ invocationPath catalog kind next c walk ∧
      walk.Pairwise (fun a b => get b < get a) ∧ ∀ a ∈ walk, get a < t := by
  induction D generalizing c t with
  | zero => exact ⟨[],rfl,trivial,List.Pairwise.nil,by simp⟩
  | succ d ih =>
    obtain ⟨o,ho,ht,hh⟩ := h
    obtain ⟨walk,hl,hW,hR,hT⟩ := ih (next o) ((get ∘ kind) o) hh
    refine ⟨kind o::walk,by simp [hl],⟨o,ho,rfl,hW⟩,List.Pairwise.cons hT hR,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ht
    · exact (hT a ha).trans ht

theorem timedBatch_congr_eligible
    (x y : O → V → List (Action C O) × Bool) (c : C) (t : V) (ls : List (O×V))
    (h : ∀ p ∈ ls, p.2 < t → x p.1 p.2 = y p.1 p.2) :
    timedBatch x c t ls = timedBatch y c t ls := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rcases p with ⟨o,v⟩
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    by_cases ht : v < t
    · have he := h (o,v) List.mem_cons_self ht
      change x o v = y o v at he
      simp only [timedBatch,ht,ite_true,he,hr]
    · simp [timedBatch,ht,hr]

theorem timed_agrees_above_raw_bound (get : O → V) (catalog : C → List O) (next : O → C)
    (D n m : ℕ) (c : C) (t : V) (hn : D ≤ n) (hm : D ≤ m)
    (hNo : ¬ RawReach get catalog next D c t) :
    timed get catalog next n c t = timed get catalog next m c t := by
  induction D generalizing n m c t with
  | zero => exact (hNo trivial).elim
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [timed]
        apply congrArg (fun q : List (Action C O) × Bool =>
          ((catalog c).map (Action.read c)++q.1,q.2))
        apply timedBatch_congr_eligible
        intro p hp hlt
        have hPerm : (ordered get (catalog c)).Perm ((catalog c).map fun o => (o,get o)) :=
          List.mergeSort_perm _ _
        obtain ⟨o,ho,rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mp hp)
        exact ih n m (next o) (get o) (by omega) (by omega)
          (fun hh => hNo ⟨o,ho,hlt,hh⟩)

/-- In a zero raw-depth-bad history every reached cutoff assay is
already exhausted at its local propagation depth. -/
theorem timed_preceding_block_and_local_raw_bound
    (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (c : C) (t : V)
    (hNo : ¬ RawReach get catalog next fuel c t) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timed get catalog next fuel c t).1) :
    ∃ j ≤ fuel, ∃ early gap late,
      ¬ RawReach get catalog next j d (get o) ∧
      (timed get catalog next j d (get o)).2 = true ∧
      (timed get catalog next fuel c t).1 =
        early ++ (timed get catalog next j d (get o)).1 ++ gap ++ Action.invoke d o :: late := by
  induction fuel generalizing c t with
  | zero => exact (hNo trivial).elim
  | succ j ih =>
    let ord := ordered get (catalog c)
    let rc := fun o v => timed get catalog next j (next o) v
    have hN : Action.invoke d o ∈ (timedBatch rc c t ord).1 := by
      change Action.invoke d o ∈ (catalog c).map (Action.read c)++(timedBatch rc c t ord).1 at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨p,_,he⟩ := List.mem_map.mp h
        cases he
      · exact h
    have hPerm : ord.Perm ((catalog c).map fun o => (o,get o)) := List.mergeSort_perm _ _
    rcases timedBatch_capture_or_descendant rc c t ord (ordered_pairwise get _) hN with
      ⟨rfl,s,hs,hS,hPass,w,z,hEq⟩ | ⟨p,hp,ht,hm,u,w,he⟩
    · obtain ⟨o',_,hq⟩ := List.mem_map.mp (hPerm.mem_iff.mp hS)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
      refine ⟨j+1,le_rfl,[],w,z,fun hh => hNo (rawReach_mono_cut _ _ _ _ _ hs.le hh),hPass,?_⟩
      simp only [timed,List.nil_append,List.append_assoc]
      exact congrArg ((catalog d).map (Action.read d) ++ ·) (by simpa only [List.append_assoc] using hEq)
    · obtain ⟨p',hp',rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mp hp)
      have hNo' : ¬ RawReach get catalog next j (next p') (get p') :=
        fun hh => hNo ⟨p',hp',ht,hh⟩
      obtain ⟨j',hj,u',gap,w',hn,hPass,hh⟩ := ih (next p') (get p') hNo' hm
      refine ⟨j',hj.trans (Nat.le_succ j),(catalog c).map (Action.read c)++u++u',
        gap,w'++w,hn,hPass,?_⟩
      change (catalog c).map (Action.read c)++(timedBatch rc c t ord).1 = _
      rw [he]
      dsimp [rc]
      rw [hh]
      simp [List.append_assoc]

theorem timedBook_common_fuel_preceding_block
    (get : O → V) (catalog : C → List O) (next : O → C)
    (D : ℕ) (t : V) (cs : List C)
    (hNo : ∀ c ∈ cs, ¬ RawReach get catalog next D c t) {d : C} {o : O}
    (h : Action.invoke d o ∈ (timedBook get catalog next D t cs).1) :
    ∃ early gap late,
      (timed get catalog next D d (get o)).2 = true ∧
      (timedBook get catalog next D t cs).1 =
        early ++ (timed get catalog next D d (get o)).1 ++ gap ++ Action.invoke d o :: late := by
  induction cs with
  | nil => simp [timedBook] at h
  | cons c cs ih =>
    have hRest : ∀ q ∈ cs, ¬RawReach get catalog next D q t := fun q h => hNo q (List.mem_cons_of_mem _ h)
    have here (hm : Action.invoke d o ∈ (timed get catalog next D c t).1) :
        ∃ early gap late, (timed get catalog next D d (get o)).2 = true ∧
          (timed get catalog next D c t).1 =
            early ++ (timed get catalog next D d (get o)).1 ++ gap ++ Action.invoke d o::late := by
      obtain ⟨j,hj,u,v,w,hn,hPass,hEq⟩ := timed_preceding_block_and_local_raw_bound get catalog next
        D c t (hNo c List.mem_cons_self) hm
      have hStable := timed_agrees_above_raw_bound get catalog next j j D d (get o) le_rfl hj hn
      rw [hStable] at hPass hEq
      exact ⟨u,v,w,hPass,hEq⟩
    cases hb : (timed get catalog next D c t).2
    · obtain ⟨u,v,w,hh,he⟩ := here (by simpa [timedBook,hb] using h)
      exact ⟨u,v,w,hh,by simpa [timedBook,hb] using he⟩
    · simp only [timedBook,hb,ite_true,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨u,v,w,hh,he⟩ := here h
        exact ⟨u,v,w++(timedBook get catalog next D t cs).1,hh,
          by simp only [timedBook,hb,ite_true,he,List.append_assoc,List.cons_append]⟩
      · obtain ⟨u,v,w,hh,he⟩ := ih hRest h
        exact ⟨(timed get catalog next D c t).1++u,v,w,hh,
          by simp only [timedBook,hb,ite_true,he,List.append_assoc]⟩

end JSP960.BookJointSurvival.Timeline
