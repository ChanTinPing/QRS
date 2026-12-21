module

public import SATEnergyFixedWindowTrueChart
@[expose] public section

/- Detached -/
/- Limbs -/
/- Limb -/
/-! Detach a physical descendant from everything above it. A variable
needs only its own marked half, incoming warning and sign. A clause
needs only its two marked halves and the analogous two incoming bits.
Keep the positional seed, not the parent history. -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 290000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

abbrev Limb := WholeHalf × MarkedPath × Stack
abbrev Var := Bool × Bool × Limb
abbrev Pair := Bool × Bool × Sibs × Limb × Limb

def drop (z : Limb) (a : HalfAddress) : Limb :=
  (wholeChild a z.1,shiftedHalfHistory z.1 z.2.1 a,fun t => z.2.2 (a::t))
def self (z : Limb) := rootWarning z.2.1
def degree (z : Var) (s : Bool) := (actualArm z.2.2.1 s).1
def arrive (z : Var) : X 0 :=
  (z.1,(defaultSignedEdge 0).2.1,self z.2.2,z.2.1)
def release (z : Var) (s : Bool) : Bool :=
  if s then decide (z.2.1=true ∨ upwardHitFrom z.2.2.2.1 [] false)
  else decide (upwardHitFrom z.2.2.2.1 [] true)

def spawn (z : Var) (s : Bool) (j : ℕ) : Pair :=
  (frameGauge (!z.1) (!s),release z s,(z.2.2.2.2 []).2 (s,j),
    drop z.2.2 (s,j,false),drop z.2.2 (s,j,true))
def report (y : Pair) : X 0 :=
  (y.1,(defaultSignedEdge 0).2.1,y.2.1,(self y.2.2.2.1 && self y.2.2.2.2))
def step (y : Pair) (b : Bool) : Var :=
  if b then (y.2.2.1.2.2,(self y.2.2.2.1 && y.2.1),y.2.2.2.2)
  else (y.2.2.1.2.1,(self y.2.2.2.2 && y.2.1),y.2.2.2.1)
def vOrder (z : Var) : Order (degree z) :=
  Order.palm (!z.1) ((z.2.2.2.2 []).1 (degree z false))
def vRead (z : Var) : Word :=
  Order.assemble (vOrder z) (fun
    | none => arrive z
    | some ⟨s,j⟩ => report (spawn z s j.val))
def cRead (y : Pair) : Word :=
  clause (frontOrder y.2.2.1.1) (fun i =>
    if i.val=0 then report y else arrive (step y (decide (i.val=2))))

/-- Shift along a path, retaining its true bare and warning data. -/
def limb (w : Space) (v : Vtx) : Limb :=
  (walkHalves (tripleBareAt w.1.1.1 v.1) v.2,
    fun k => (walkHalves (tripleBareAt w.1.1.1 v.1) v.2,
      subWord v.2 ((tripleMarkAt w.1.1.2 v.1 (v.2.length+k)).2)),
    fun t => w.2 v.1 (v.2 ++ t))
def focus (w : Space) (v : Vtx) : Var :=
  (!(flip w v),decide (sceneIncoming w.1.1 v),limb w v)

theorem limb_warn (w : Space) (v : Vtx) (a : TapeAddress) :
    warningRead (limb w v).2.1 a = warningRead (tripleMarkAt w.1.1.2 v.1) (v.2++a) := by
  unfold warningRead limb
  simp only [List.length_append,mem_subWord]

theorem limb_down (w : Space) (v : Vtx) (a : HalfAddress) :
    drop (limb w v) a = limb w (v.1,v.2++[a]) := by
  have hr (k : ℕ) :
      subAddressCode a (subWord v.2 ((tripleMarkAt w.1.1.2 v.1 (v.2.length+(k+1))).2)) =
        subWord (v.2++[a]) ((tripleMarkAt w.1.1.2 v.1 ((v.2++[a]).length+k)).2) := by
    have he : (v.2++[a]).length+k = v.2.length+(k+1) := by
      simp only [List.length_append,List.length_cons,List.length_nil];omega
    rw [he]
    ext l
    simp [mem_subWord]
  unfold drop limb shiftedHalfHistory
  simp only [walkHalves_append,walkHalves,hr,List.append_assoc,List.singleton_append]

theorem limb_up (w : Space) (hw : sceneMatches w.1.1) (v : Vtx) (s : Bool) :
    upwardHitFrom (limb w v).2.1 [] s = upwardHitFrom (tripleMarkAt w.1.1.2 v.1) v.2 s := by
  have hb : (tripleMarkAt w.1.1.2 v.1 0).1 = tripleBareAt w.1.1.1 v.1 := (hw.2 v.1).1
  unfold upwardHitFrom completeLocalSafe
  simp only [List.nil_append,limb_warn,hb,walkHalves]
  rfl

theorem limb_off (w : Space) (v : Vtx) (a : HalfAddress) :
    self (drop (limb w v) a) = warningRead (tripleMarkAt w.1.1.2 v.1) (v.2++[a]) := by
  unfold self rootWarning drop
  rw [shiftedHalf_warning,limb_warn]

theorem focus_sign (w : Space) (v : Vtx) :
    arrive (focus w v) = (layout w).head v := by
  have hs (b : Bool) : frameGauge b true = !b := by cases b <;> rfl
  unfold arrive focus self rootWarning Layout.head
  simp only [hs,limb_warn,List.append_nil]
  rfl

theorem release_true (w : Space) (hw : sceneMatches w.1.1) (v : Vtx) (s : Bool) :
    release (focus w v) s = decide (Layout.forward (x:=w.1.1) v s) := by
  cases s <;> simp [release,Layout.forward,focus,limb_up w hw]

theorem focus_report (w : Space) (hw : sceneMatches w.1.1) (v : Vtx) (s : Bool) (j : ℕ) :
    report (spawn (focus w v) s j) = (layout w).extra v s j := by
  simp only [report,spawn,release_true w hw]
  simp only [focus,Bool.not_not,limb_off,Layout.extra]
  simp [layout]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem child (w : Space) (hw : sceneMatches w.1.1) (v : Vtx) (s : Bool) (j : ℕ) (b : Bool) :
    step (spawn (focus w v) s j) b = focus w (v.1,v.2++[(s,j,b)]) := by
  cases b <;> simp only [step,spawn,release_true w hw,Bool.false_eq_true,ite_true,ite_false] <;>
    simp only [focus,limb_off] <;>
    simp only [limb_down,flip,List.reverseRecOn_concat,sceneIncoming,
      receivedWarning_snoc,childIncoming,Layout.forward] <;> cases s <;> simp [limb]

#print axioms child
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

/- Branch -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 270000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

theorem v_order (w : Space) (v : Vtx) : vOrder (focus w v) = (layout w).order v := by
  simp [vOrder,focus,limb,layout,degree,rootChildCount]
  rfl

theorem v_node (w : Space) (hw : sceneMatches w.1.1) (v : Vtx) :
    vRead (focus w v) = book.table w ((layout w).code.vv v) := by
  change _ = (layout w).code.read (layout w).nodes ((layout w).code.vv v)
  rw [Coding.read_v]
  change _ = Order.assemble (N:=degree (focus w v)) ((layout w).order v) ((layout w).varWord v)
  rw [vRead,v_order]
  congr 1
  funext z
  rcases z with _|⟨s,j⟩
  · exact focus_sign w v
  exact focus_report w hw v s j.val

theorem c_node (w : Space) (hw : sceneMatches w.1.1) (v : Vtx) (s : Bool) (j : ℕ) :
    cRead (spawn (focus w v) s j) = book.table w ((layout w).code.cc (some (v,s,j))) := by
  let c : Cl := some (v,s,j)
  change _ = (layout w).code.read (layout w).nodes ((layout w).code.cc c)
  rw [Coding.read_c]
  change _ = clause ((layout w).perm c) ((layout w).clWord c)
  have hp : frontOrder (spawn (focus w v) s j).2.2.1.1 = (layout w).perm c := by
    simp [spawn,focus,limb,layout,c,arrange]
  rw [cRead,hp]
  congr 1
  funext i
  by_cases hi : i.val=0
  · simp only [hi,ite_true,c,Layout.clWord,focus_report w hw]
  simp only [hi,ite_false,c,Layout.clWord,child w hw,focus_sign,vtx,namedRootPort]

#print axioms v_node
#print axioms c_node
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

/- Chase -/
/-! From the actual dictionary to a recursive test with one copy of
each incident subtree. Incoming slots are excluded arithmetically. -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 320000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

def childIndex (y : Pair) (b : Bool) :=
  (frontOrder y.2.2.1.1 (if b then 2 else 1)).val
def portNo (z : Var) (s : Bool) (j : ℕ) := Order.tell (vOrder z) (s,j)
def accept : Cyl → (Var → Prop) × (Pair → Prop)
  | .any => (fun _ => True,fun _ => True)
  | .openWord k P T =>
    (fun z => (vRead z).1.1=k ∧ P (vRead z)=true ∧
        ∀ s j, j<degree z s → ∀ i : Fin k, i.val=portNo z s j →
          (accept (T i)).2 (spawn z s j),
     fun y => (cRead y).1.1=k ∧ P (cRead y)=true ∧
        ∀ b, ∀ i : Fin k, i.val=childIndex y b →
          (accept (T i)).1 (step y b))

theorem exclude_v (z : Var) (s : Bool) (j : ℕ) (h : j<degree z s) :
    portNo z s j ≠ (vRead z).2.val := by
  unfold portNo
  rw [Order.good _ s _ h]
  exact fun he => Option.some_ne_none _ ((vOrder z).injective (Fin.ext he))

theorem exclude_c (y : Pair) (b : Bool) : childIndex y b ≠ (cRead y).2.val := by
  intro he
  have hi : (if b then 2 else 1 : Fin 3) = 0 :=
    (frontOrder y.2.2.1.1).injective (Fin.ext he)
  cases b <;> simp at hi

abbrev V (w : Space) (v : Vtx) := (layout w).code.vv v
abbrev C (w : Space) (v : Vtx) (s : Bool) (j : ℕ) :=
  (layout w).code.cc (some (v,s,j))

theorem child_C (w : Space) (v : Vtx) (s : Bool) (j : ℕ) :
    portNo (focus w v) s j :: V w v = C w v s j := by
  rw [portNo,v_order];rfl

theorem child_V (w : Space) (v : Vtx) (s : Bool) (j : ℕ) (b : Bool) :
    childIndex (spawn (focus w v) s j) b :: C w v s j =
      V w (v.1,v.2++[(s,j,b)]) := by
  rw [V,Coding.vv_child _ v]
  simp [childIndex,spawn,focus,limb,layout,Layout.code,arrange,C]

theorem chase (w : Space) (hw : sceneMatches w.1.1) (t : Cyl) :
    (∀ v : Vtx, check (book.table w) t (V w v) → (accept t).1 (focus w v)) ∧
    (∀ (v : Vtx) (s : Bool) (j : ℕ), check (book.table w) t (C w v s j) →
      (accept t).2 (spawn (focus w v) s j)) := by
  induction t with
  | any => exact ⟨fun _ _ => trivial,fun _ _ _ _ => trivial⟩
  | openWord k P T ih =>
    constructor
    · intro v h
      have hn : book.table w (V w v) = vRead (focus w v) := (v_node w hw v).symm
      rw [check,hn] at h
      rw [accept]
      refine ⟨h.1,h.2.1,?_⟩
      intro s j hj i hi
      apply (ih i).2
      have ha := h.2.2 i (fun hbad => exclude_v (focus w v) s j hj (hi.symm.trans hbad))
      rw [hi,child_C] at ha
      exact ha
    intro v s j h
    have hn : book.table w (C w v s j) = cRead (spawn (focus w v) s j) := (c_node w hw v s j).symm
    rw [check,hn] at h
    rw [accept]
    refine ⟨h.1,h.2.1,?_⟩
    intro b i hi
    rw [child w hw]
    apply (ih i).1
    have ha := h.2.2 i (fun hbad => exclude_c (spawn (focus w v) s j) b (hi.symm.trans hbad))
    rw [hi,child_V] at ha
    exact ha

theorem starts (w : Space) (hw : sceneMatches w.1.1) (T : Fin 3 → Cyl)
    (h : ∀ i, check (book.table w) (T i) [i.val]) :
    ∀ i, (accept (T i)).1 (focus w (i,[])) :=
  fun i => (chase w hw (T i)).1 _ (h i)
#print axioms starts
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

/- LimbMeas -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 320000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

theorem drop_m (a : HalfAddress) : Measurable (fun z => drop z a) := by
  have h := (wholeChild_measurable a).comp (measurable_fst : Measurable (Prod.fst : Limb → _))
  refine h.prodMk (Measurable.prodMk ?_ ?_)
  · apply Measurable.of_eval
    intro d
    exact h.prodMk ((measurable_of_countable (subAddressCode a)).comp
      (measurable_snd.comp ((measurable_pi_apply (d+1)).comp (measurable_fst.comp measurable_snd))))
  exact Measurable.of_eval fun t => (measurable_pi_apply (a::t)).comp
    (measurable_snd.comp measurable_snd)
theorem self_m : Measurable self :=
  rootWarning_measurable.comp (measurable_fst.comp measurable_snd)
theorem degree_m : Measurable degree :=
  Measurable.of_eval fun s => (actualArm_count_measurable s).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
theorem arrive_m : Measurable arrive :=
  measurable_fst.prodMk (measurable_const.prodMk
    ((self_m.comp (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd)))
theorem release_m (s : Bool) : Measurable (fun z => release z s) := by
  have hr : Measurable (fun z : Var => z.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  cases s
  · exact Layout.bit ((completeLocalSafe_measurable [] true).comp hr).not
  have h : Measurable (fun z : Var => z.2.1=true ∨ upwardHitFrom z.2.2.2.1 [] false) :=
    ((measurable_fst.comp measurable_snd).eq measurable_const).or
    ((completeLocalSafe_measurable [] false).comp hr).not
  convert Layout.bit h using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [release,ite_true,decide_eq_true_eq]

theorem ticket_m : Measurable (fun z : Var => z.2.2.2.2 []) :=
  (measurable_pi_apply []).comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))

theorem spawn_m (s : Bool) (j : ℕ) : Measurable (fun z => spawn z s j) := by
  have hc (b) := (drop_m (s,j,b)).comp (measurable_snd.comp
      (measurable_snd : Measurable (Prod.snd : Var → _)))
  exact ((measurable_of_countable (fun q : Bool => frameGauge (!q) (!s))).comp
      measurable_fst).prodMk ((release_m s).prodMk
      (((measurable_pi_apply (s,j)).comp (measurable_snd.comp ticket_m)).prodMk
        ((hc false).prodMk (hc true))))
theorem report_m : Measurable report := by
  have hc : Measurable (fun y : Pair => y.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact measurable_fst.prodMk (measurable_const.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_of_countable (fun u : Bool × Bool => u.1 && u.2)).comp
        ((self_m.comp (measurable_fst.comp hc)).prodMk (self_m.comp (measurable_snd.comp hc))))))
theorem step_m (b : Bool) : Measurable (fun y => step y b) := by
  have hc : Measurable (fun y : Pair => y.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hh : Measurable (fun y : Pair => y.2.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h (f : Pair → Limb) (hf : Measurable f) :
      Measurable (fun y : Pair => self (f y) && y.2.1) :=
    (measurable_of_countable (fun u : Bool × Bool => u.1 && u.2)).comp
      ((self_m.comp hf).prodMk (measurable_fst.comp measurable_snd))
  cases b
  · exact (measurable_fst.comp hh).prodMk
      ((h _ (measurable_snd.comp hc)).prodMk (measurable_fst.comp hc))
  exact (measurable_snd.comp hh).prodMk
    ((h _ (measurable_fst.comp hc)).prodMk (measurable_snd.comp hc))

theorem cRead_m : Measurable cRead := by
  let f (y : Pair) (i : Fin 3) := if i.val=0 then report y else arrive (step y (decide (i.val=2)))
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i.val=0
    · simp only [f,hi,ite_true];exact report_m
    simp only [f,hi,ite_false];exact arrive_m.comp (step_m _)
  exact (measurable_of_countable (fun z : Fin 3 × (Fin 3 → X 0) => clause (frontOrder z.1) z.2)).comp
    ((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk hf)

theorem snap_m (u : Layout.Snapshot) :
    Measurable (fun z => (⟨degree z,vOrder z⟩ : Layout.Snapshot)=u) := by
  have he : (fun z => (⟨degree z,vOrder z⟩ : Layout.Snapshot)=u) =
      (fun z => ∃ N : Bool → ℕ, degree z = N ∧
        (⟨N,Order.palm (N:=N) (!z.1) ((z.2.2.2.2 []).1 (N false))⟩ : Layout.Snapshot) = u) := by
    funext z
    apply propext
    constructor
    · exact fun h => ⟨_,rfl,h⟩
    rintro ⟨_,rfl,h⟩
    exact h
  rw [he]
  apply Measurable.exists
  intro N
  exact (degree_m.eq measurable_const).and ((measurable_of_countable
    (fun p : Bool × Fin (N false + 1) =>
      (⟨N,Order.palm (N:=N) (!p.1) p.2⟩ : Layout.Snapshot)=u)).comp
        (measurable_fst.prodMk ((measurable_pi_apply (N false)).comp (measurable_fst.comp ticket_m))))

theorem vRead_m : Measurable vRead := by
  let f : Var → Layout.Snapshot → Word := fun z u => Order.assemble u.2 (fun
    | none => arrive z
    | some ⟨s,j⟩ => report (spawn z s j.val))
  have hf (u : Layout.Snapshot) : Measurable (fun z => f z u) := by
    apply (measurable_of_countable (Order.assemble u.2)).comp
    apply Measurable.of_eval
    rintro (_|⟨s,j⟩)
    · exact arrive_m
    · exact report_m.comp (spawn_m s j.val)
  have he : vRead = fun z => f z ⟨degree z,vOrder z⟩ := by
    funext z
    unfold f vRead
    congr 1
    funext i;rcases i with _|⟨s,j⟩ <;> rfl
  rw [he]
  exact Layout.on_discrete (fun z => ⟨degree z,vOrder z⟩) snap_m f hf

theorem slot_m (s : Bool) (j : ℕ) : Measurable (fun z => portNo z s j) :=
  Layout.on_discrete (I:=Layout.Snapshot) (fun z => ⟨degree z,vOrder z⟩) snap_m
    (fun _ u => Order.tell u.2 (s,j)) (fun _ => measurable_const)
theorem index_m (b : Bool) : Measurable (fun y => childIndex y b) :=
  (measurable_of_countable (fun i : Fin 3 => (frontOrder i (if b then 2 else 1)).val)).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))

theorem event_m (t : Cyl) : Measurable (accept t).1 ∧ Measurable (accept t).2 := by
  induction t with
  | any => exact ⟨measurable_const,measurable_const⟩
  | openWord k P T ih =>
    rw [accept]
    constructor
    · refine (((measurable_of_countable (fun p : Word => p.1.1)).comp vRead_m).eq measurable_const).and ?_
      refine (((measurable_of_countable P).comp vRead_m).eq measurable_const).and ?_
      refine Measurable.forall fun s => Measurable.forall fun j => ?_
      exact ((measurable_of_countable (fun m : ℕ => j < m)).comp
        ((measurable_pi_apply s).comp degree_m)).imp (Measurable.forall fun i =>
          (measurable_const.eq (slot_m s j)).imp ((ih i).2.comp (spawn_m s j)))
    refine (((measurable_of_countable (fun p : Word => p.1.1)).comp cRead_m).eq measurable_const).and ?_
    refine (((measurable_of_countable P).comp cRead_m).eq measurable_const).and ?_
    exact Measurable.forall fun b => Measurable.forall fun i =>
      (measurable_const.eq (index_m b)).imp ((ih i).1.comp (step_m b))

#print axioms event_m
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
