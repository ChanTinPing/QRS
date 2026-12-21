module

public import SATEnergyFixedWindowMarkLaw
public import SATEnergyActualFactoryCappedLimit
@[expose] public section

/- Fresh -/
/-! The conditional step seen at any incidence in a newly redrawn table
is the same *word* kernel used by the rounded finite-window limit.
The signed bit belongs to the hidden colour and remains inside each word. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
set_option maxHeartbeats 175000

section
variable {A X D : Type} [Fintype A] [Fintype X] {u : ℕ} [NeZero (u*3)]
    (G : Garden A X D (u*3))

def mateWord (m : SideMark X u) : Probe.Law (X × Fin (u*3)) :=
  if m.1 then
    colorConditional (fun z => G.left z.1 z.2) (rawMacroPositionLaw (b:=u*3) G.q)
      (G.right m.2.1 m.2.2)
  else
    colorConditional (fun z => G.right z.1 z.2) (rawMacroPositionLaw (b:=u*3) G.q)
      (G.left m.2.1 m.2.2)

def fresh (t : Inquiry X u) (z : SideMark X u) : ℝ≥0∞ :=
  if z.1 = !t.2.1.1 then ENNReal.ofReal ((mateWord G t.2.1).w z.2) else 0

theorem fresh_flip (t : Inquiry X u) (z : SideMark X u)
    (h : fresh G t z ≠ 0) : z.1 = !t.2.1.1 := by
  by_contra e
  exact h (ite_eq_right e)

theorem fresh_sum (t : Inquiry X u) (f : SideMark X u → ℝ≥0∞) :
    (∑' z, fresh G t z * f z) =
    ∑' w, ENNReal.ofReal ((mateWord G t.2.1).w w) * f (!t.2.1.1,w) := by
  rw [tsum_fintype,tsum_fintype,Fintype.sum_prod_type,Finset.sum_eq_single (!t.2.1.1)]
  · simp [fresh]
  · intro s _ hs
    simp [fresh,hs]
  · simp

end

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)
abbrev X := RedrawState s.deg s.r s.u
abbrev G := redrawGarden s.deg s.l s.r s.matchCount
abbrev L := Marked.redL s.deg s.l s.r
abbrev R := Marked.redR s.deg s.l s.r s.matchCount
abbrev visible := visit s.l s.r s.matchCount s.L s.R
abbrev symbol := expose s.l s.r s.matchCount s.L s.R

def Compatible (pad : Bool × Y) (H : Bool → Bool × Y → Measure (AtWordPort (Bool × Y))) : Prop :=
  ∀ a : s.colours,
    (uniformDraw pad (fun z : {i // s.l i = a.val} => clPort s.l z.val) = H true a.val) ∧
    (uniformDraw pad (fun z : {i // s.l i = a.val} =>
      varPort s.r (balancedSocketEquiv s.l s.r s.matchCount z.val)) = H false a.val)

omit [Fintype Y] in
theorem visible_key (t : Inquiry s.X s.u) :
    (s.visible t).2.2.1 =
      if t.2.1.1 then s.R t.2.1.2.1 t.2.1.2.2 else s.L t.2.1.2.1 t.2.1.2.2 := by
  obtain ⟨x,⟨b,z,i⟩,d⟩ := t
  cases b
  · change exposedL s.L z (finProdFinEquiv.symm i) = s.L z i
    unfold exposedL
    rw [Equiv.apply_symm_apply]
  · change exposedR s.l s.r s.matchCount s.R z (balancedPhysical s.l s.r s.matchCount i) =
      s.R z i
    unfold exposedR
    rw [Equiv.symm_apply_apply]

theorem draw_eq {H : Bool → Bool × Y → Measure (AtWordPort (Bool × Y))}
    {pad : Bool × Y} (hs : s.Compatible pad H) (t : Inquiry s.X s.u) :
    draw (mateWord s.G t.2.1) (fun z => s.symbol (!t.2.1.1,z)) =
      H (s.visible t).2.1 (s.visible t).2.2.1 := by
  rw [s.visible_key]
  obtain ⟨x,⟨b,z,i⟩,d⟩ := t
  cases b
  · let a := s.G.left z i
    exact (Marked.toVariable s.deg s.l s.r s.matchCount pad a).trans (hs a).2
  · let a := s.G.right z i
    exact (Marked.toClause s.deg s.l s.r s.matchCount pad a).trans (hs a).1

theorem row {H : Bool → Bool × Y → Measure (AtWordPort (Bool × Y))}
    {pad : Bool × Y} (hs : s.Compatible pad H) (t : Inquiry s.X s.u) (g : AtWordPort (Bool × Y) → ℝ≥0∞) :
    (∑' m, fresh s.G t m * g (s.symbol m)) =
    ∑' p, visitK H (s.visible t) p * g p := by
  rw [fresh_sum]
  unfold visitK
  rw [← s.draw_eq hs t]
  exact (marked_draw_unfold _ _ _).symm

#print axioms row
end Frame
end Response.SATModel.EnergyBridge.WindowTrace
end

/- Fits -/
/-! Exact root and both marked continuations for the same public table.
No restriction on the isolated rows removed in making that table fit. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary

theorem change_fin {I A : Type} (s t : Fintype I) (pad : A) (f : I → AtWordPort A) :
    @uniformDraw I A s pad f = @uniformDraw I A t pad f := by
  rw [Subsingleton.elim s t]

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)
abbrev clause (x : s.X) (i : Fin s.u) := clPort (exposedL s.L x) (i,0)

abbrev root (pad : Bool × Y) := uniformDraw pad (fun i : Fin s.u => clPort s.l (i,0))

theorem root_draw (pad : Bool × Y) :
    draw (macroMarkLaw s.G.q (fun (x : s.X) (i : Fin s.u) => (x,i)))
      (fun z => s.clause z.1 z.2) = s.root pad := by
  apply Measure.ext_of_singleton
  intro p
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have ne : Nonempty (Fin s.u) := inferInstance
  unfold Frame.root
  rw [uniformDraw,dite_eq_left ne]
  change (draw (macroMarkLaw s.G.q (fun (x : s.X) (i : Fin s.u) => (x,i)))
    (fun z => s.clause z.1 z.2)).real {p} =
    (draw (Probe.uniform (Fin s.u)) (fun i => clPort s.l (i,0))).real {p}
  rw [draw_point,draw_point,macroMarkLaw,avg_mix]
  simp only [avg_push]
  exact Marked.avgRoot s.deg s.l s.r s.matchCount (fun t => if t = p then 1 else 0)
end Frame

section Table
variable {Y V : Type} [Fintype Y] [Fintype V]
  (c : ExactClauseWord (Bool × Y) → ℕ) (v : V → ℕ) (f : V → CountedReport (Bool × Y))
  [NeZero (integerMacroCount c)] (S : Finset (VariableRows v))
  (hIso : ∀ x ∈ S, varRowDegree v f x = 0)
  (hBal : ∀ a, (∑ t, c t * finitePortCount (exactClauseWord t) a) =
    ∑ t, v t * finitePortCount (f t) a)
  (hfit : (Nat.card (RetainedRows S) : ℝ) * density ≤ integerMacroCount c)

theorem table_root (pad : Bool × Y) :
    (tableFrame c exactClauseWord (fun t => t.property) v f S hIso hBal hfit).root pad =
      uniformDraw pad (fun i : ClauseRows c => rootMark i.1) := by
  let e := (Fintype.equivFin (ClauseRows c)).symm
  refine Eq.trans ?_ (uniformDraw_equiv pad e (fun i => rootMark i.1))
  apply congrArg (uniformDraw pad)
  funext j
  exact flatten_clause c exactClauseWord (fun t => t.property) (j,0)

theorem table_compatible (pad : Bool × Y)
    (H : Bool → Bool × Y → Measure (AtWordPort (Bool × Y)))
    (hl : ∀ a, markedDraw pad c exactClauseWord a = H true a)
    (hr : ∀ a, markedDraw pad v f a = H false a) :
    (tableFrame c exactClauseWord (fun t => t.property) v f S hIso hBal hfit).Compatible pad H := by
  intro a
  have hb := fittedWordColours_balance c exactClauseWord (fun t => t.property) v f S hIso hBal
  constructor
  · refine Eq.trans ?_ ((table_clause c exactClauseWord (fun t => t.property) pad a.val).trans (hl _))
    exact change_fin _ _ _ _
  · refine Eq.trans ?_ ((table_variable c exactClauseWord (fun t => t.property) v f S hIso pad
      a.val hb).trans (hr _))
    exact change_fin _ _ _ _
end Table

variable {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (d D N : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) [NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ)))]
    (hs : ActualProfileSlack d D N φ)

theorem fitted_root (pad : Bool × Y) :
    (fittedFrame d D N hφ hs).root pad = roundedRoot d φ pad N := by
  dsimp only [fittedFrame]
  apply table_root

theorem fitted_compatible (pad : Bool × Y) :
    (fittedFrame d D N hφ hs).Compatible pad (roundedChild d D φ pad N) := by
  dsimp only [fittedFrame]
  apply table_compatible
  · intro a
    rfl
  · intro a
    rfl

#print axioms Frame.root_draw
#print axioms fitted_root
#print axioms fitted_compatible
end Response.SATModel.EnergyBridge.WindowTrace
end

/- Run -/
/-! Consume the genuine coded replacement reader. The live part drains
by the same geometric budget as the reservoir exploration. Trailing idle
symbols are kept, so even tests of the full fixed-length code are covered. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 170000
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary Schedule

section Budget
variable {X : Type} {u p : ℕ} (v : Inventory p u)
abbrev Pending (X : Type) (u : ℕ) := List (SideMark X u × ℕ)

def cost (q : Pending X u) : ℕ := (q.map (fun s => (max 3 (u*3)+1)^(s.2+1))).sum

theorem cost_live (t : SideMark X u × ℕ) (q : Pending X u) : 0 < cost (t::q) := by
  simp only [cost,List.map_cons,List.sum_cons]
  exact Nat.add_pos_left (by positivity) _

theorem cost_step (t : SideMark X u × ℕ) (q : Pending X u) (z : SideMark X u) :
    cost (q ++ nominalChildren v z t.2) < cost (t::q) := by
  let D := max 3 (u*3)
  have ht : (localMarks v z).length ≤ D := by
    unfold localMarks
    split
    · rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_ofFn]; exact le_max_right _ _)
    · rw [List.length_ofFn]
      exact le_max_left _ _
  have hp : cost (nominalChildren v z t.2) ≤ D * (D+1)^t.2 := by
    by_cases hf : t.2 = 0
    · simp [hf,cost,nominalChildren]
    · unfold cost nominalChildren
      rw [ite_eq_right hf,List.map_map]
      simp only [Function.comp_def,Nat.sub_add_cancel (Nat.pos_of_ne_zero hf)]
      rw [SocketQueue.sum_const_names]
      exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans ht)
  change ((q ++ nominalChildren v z t.2).map (fun s => (D+1)^(s.2+1))).sum <
    ((t::q).map (fun s => (D+1)^(s.2+1))).sum
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  rw [add_comm,pow_succ',add_mul,one_mul]
  exact Nat.add_lt_add_right (lt_of_le_of_lt hp (Nat.lt_add_of_pos_right (by positivity))) _

theorem cost_root (x : X) (j : Fin u) (d : ℕ) :
    cost (nominalClauseRoot x j d) = 3 * (max 3 (u*3)+1)^(d+1) := by
  simp [cost,nominalClauseRoot,List.ofFn_succ]
  omega
end Budget

section Run
variable {A X D : Type} [Fintype A] [Fintype X] {u p : ℕ} [NeZero (u*3)]
    (G : Garden A X D (u*3)) (v : Inventory p u)
    (L : ℕ) (start : Pending X u)
    (f : EncodedEvents (NominalEvent X u) L → ℝ)

abbrev Report (X : Type) (u : ℕ) := List (NominalEvent X u)
abbrev readRun (k : ℕ) (q : Report X u) :=
  replacementRun (idealNominalTransition G v L start) f k (encodeEvents L q)

theorem rr_nonneg (hf : ∀ m, 0 ≤ f m) (hf' : ∀ m, f m ≤ 1) (k : ℕ) (q : Report X u) :
    0 ≤ readRun G v L start f k q := (replacementRun_range _ _ hf hf' _ _).1

theorem step_run (k : ℕ) (q : Report X u) (hq : q.length ≤ L) :
    readRun G v L start f (k+1) q =
      avg (nominalRootRead G ((q.foldl (nominalAdvance v) start).head?.map Prod.fst))
        (fun z => readRun G v L start f k (q ++ [z])) := by
  unfold readRun replacementRun
  rw [runReader,idealNominalTransition,avg_push]
  simp only [appendEvent,decodeEvents_encode _ _ hq]

theorem empty_run (k : ℕ) (q : Report X u) (hq : q.length + k = L)
    (h0 : q.foldl (nominalAdvance v) start = []) :
    readRun G v L start f k q = f (encodeEvents L (q ++ List.replicate k .idle)) := by
  induction k generalizing q with
  | zero => simp [readRun,replacementRun,runReader]
  | succ k ih =>
    rw [step_run _ _ _ _ _ _ _ (by omega),h0]
    simp only [List.head?_nil,Option.map_none,nominalRootRead,avg_push,avg_const]
    rw [ih (q ++ [NominalEvent.idle]) (by simp only [List.length_append,List.length_singleton]; omega)
      (by rw [List.foldl_append,h0]; rfl)]
    rw [List.append_assoc,List.replicate_succ]
    rfl

theorem active_run (k : ℕ) (q : Report X u) (hq : q.length ≤ L)
    (t : SideMark X u × ℕ) (tail : Pending X u)
    (h : q.foldl (nominalAdvance v) start = t::tail) :
    readRun G v L start f (k+1) q =
      avg (mateWord G t.1) (fun z =>
        readRun G v L start f k (q ++ [.got (!t.1.1,z)])) := by
  rw [step_run _ _ _ _ _ _ _ hq,h]
  obtain ⟨⟨b,x,i⟩,d⟩ := t
  cases b <;> simp [nominalRootRead,mateWord,avg_push]

def padded (n : ℕ) (q : Report X u) := encodeEvents n (q ++ List.replicate (n-q.length) .idle)

variable (C : Inquiry X u → SideMark X u → List (Inquiry X u))
    (hc : ∀ t z, (C t z).map Prod.snd = nominalChildren v z t.2.2)
    (hf : ∀ s, 0 ≤ f s) (hf' : ∀ s, f s ≤ 1)

include hc hf hf' in
theorem scan_eq (k : ℕ) (q : Report X u) (hq : q.length + k = L)
    (a : List (Inquiry X u)) (ha : q.foldl (nominalAdvance v) start = a.map Prod.snd)
    (hk : cost (a.map Prod.snd) ≤ k) :
    ENNReal.ofReal (readRun G v L start f k q) =
    scan (fresh G) C k a (fun l =>
      ENNReal.ofReal (f (padded L (q ++ l.map (fun r => .got r.2))))) := by
  induction k generalizing q a with
  | zero =>
    cases a with
    | nil =>
      rw [Schedule.scan,empty_run G v L start f _ q hq ha]
      simp [padded,show L - q.length = 0 from by omega]
    | cons t a => exact (not_lt_of_ge hk (cost_live t.2 (a.map Prod.snd))).elim
  | succ k ih =>
    cases a with
    | nil =>
      rw [Schedule.scan,empty_run G v L start f _ q hq ha]
      simp [padded,show L - q.length = k+1 from by omega]
    | cons t a =>
      rw [active_run G v L start f k q (by omega) t.2 (a.map Prod.snd) ha,Schedule.scan,fresh_sum]
      rw [avg,ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg ((mateWord G t.2.1).nonneg z)
        (replacementRun_range _ _ hf hf' _ _).1),tsum_fintype]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ENNReal.ofReal_mul ((mateWord G t.2.1).nonneg z)]
      let m : SideMark X u := (!t.2.1.1,z)
      have hx : (q ++ [NominalEvent.got m]).foldl (nominalAdvance v) start =
          (a ++ C t m).map Prod.snd := by
        rw [List.foldl_append,ha,List.map_append,hc]
        rfl
      have hy : cost ((a ++ C t m).map Prod.snd) ≤ k := by
        rw [List.map_append,hc]
        exact Nat.le_of_lt_succ ((cost_step v t.2 (a.map Prod.snd) m).trans_le hk)
      rw [ih (q ++ [NominalEvent.got m]) (by simp only [List.length_append,List.length_singleton]; omega)
        (a ++ C t m) hx hy]
      simp only [List.map_cons,List.append_assoc,List.singleton_append,m]

#print axioms scan_eq
end Run
end Response.SATModel.EnergyBridge.WindowTrace
end

/- Prob -/
/-! Compare any bounded test of the finite coded root to an exchangeable
test on physical addresses. The test is allowed to be random; domination
need only hold after averaging the private randomness. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 205000
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary Schedule
attribute [local instance] listSpace listSingle

namespace Schedule
variable {S Z : Type} (K : S → Z → ℝ≥0∞) (C : S → Z → List S)

inductive Live : List S → List (S × Z) → Prop where
  | nil : Live [] []
  | cons {s z t l} : K s z ≠ 0 → Live (t ++ C s z) l → Live (s :: t) ((s,z) :: l)

theorem scan_mono (k : ℕ) (a : List S)
    {f g : List (S × Z) → ℝ≥0∞}
    (h : ∀ l, Live K C a l → l.length ≤ k → f l ≤ g l) :
    scan K C k a f ≤ scan K C k a g := by
  induction k generalizing a f g with
  | zero =>
    cases a with
    | nil => exact h [] .nil (by simp)
    | cons => exact le_rfl
  | succ k ih =>
    cases a with
    | nil => exact h [] .nil (by simp)
    | cons s t =>
      rw [scan,scan]
      refine (_root_.tsum_le_tsum (α := ENNReal)) fun z => ?_
      by_cases hz : K s z = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (ih _ (fun l hl hk => h _ (.cons hz hl) (Nat.succ_le_succ hk))) bot_le

theorem scan_sum {I : Type} [Fintype I] (w : I → ℝ≥0∞)
    (f : I → List (S × Z) → ℝ≥0∞) (k : ℕ) (a : List S) :
    scan K C k a (fun l => ∑ i, w i * f i l) = ∑ i, w i * scan K C k a (f i) := by
  induction k generalizing a f with
  | zero =>
    cases a <;> simp [scan]
  | succ k ih =>
    cases a with
    | nil => rfl
    | cons s t =>
      rw [scan]
      have h (z : Z) := ih (fun i l => f i ((s,z)::l)) (t ++ C s z)
      simp only [h,scan,mul_sum,← ENNReal.tsum_mul_left]
      rw [Summable.tsum_finsetSum (fun _ _ => (CompleteLattice.summable (α := ℝ≥0∞)))]
      exact Finset.sum_congr rfl fun i _ => tsum_congr fun z => mul_left_comm _ _ _
end Schedule

abbrev LogEntry (A : Type) := Visit A × AtWordPort A
def opening {A : Type} (d : ℕ) (p : AtWordPort A) : List (Visit A) :=
  (off false d p true).map (nameSlot [])

def observe {A : Type} (d : ℕ) (f : AtWordPort A → List (LogEntry A) → Prop) :
    Set (List (AtWordPort A)) :=
  {w | match w with
    | [] => False
    | p::tail => f p (labelled frontier (opening d p) tail)}

theorem initial {A : Type} (d : ℕ) (p : AtWordPort A) :
    expand d none p = some ((opening d p).map Prod.snd) := by
  simp [expand,opening,nameSlot,off,children,Function.comp_def]

theorem reading_root {A : Type} [Countable A] (d : ℕ) (pad : A)
    (ρ : Measure (AtWordPort A)) (H : Bool → A → Measure (AtWordPort A))
    (f : AtWordPort A → List (LogEntry A) → Prop) :
    complete (reading pad ρ H) d none (observe d f) =
    ∑' p, ρ {p} * complete (reading pad ρ H) d (some ((opening d p).map Prod.snd))
      {l | f p (labelled frontier (opening d p) l)} := by
  have hm : MeasurableSet (observe d f) := trivial
  rw [complete_cons _ _ _ (by simp),Measure.sum_apply _ hm]
  apply tsum_congr
  intro p
  rw [_root_.smul_apply,smul_eq_mul,Measure.map_apply (measurable_of_countable _) hm,initial]
  rfl

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)
abbrev jobs := downward s.l s.r Prod.fst s.matchCount s.L s.R
abbrev rootTasks (x : s.X) (i : Fin s.u) (d : ℕ) :=
  (nominalClauseRoot x i d).map (askChild s.l s.r s.matchCount s.L s.R [])
abbrev annotate (pair : Inquiry s.X s.u × SideMark s.X s.u) :=
  (s.visible pair.1,s.symbol pair.2)

omit [Fintype Y] in
theorem initial_jobs (x : s.X) (i : Fin s.u) (d : ℕ) :
    (s.rootTasks x i d).map s.visible = opening d (s.clause x i) := by
  simp only [rootTasks,nominalClauseRoot,visible,askChild,visit,List.ofFn_eq_map,List.map_map,
    Function.comp_def,clause_slot,opening,clause,clPort,off,Bool.true_or,List.filter_true,
    nameSlot]

omit [Fintype Y] in
theorem job_children (t : Inquiry s.X s.u) (z : SideMark s.X s.u) :
    (s.jobs t z).map Prod.snd = nominalChildren s.names z t.2.2 := by
  simp [jobs,downward,askChild,names,Function.comp_def]

variable {pad : Bool × Y} {H : Bool → Bool × Y → Measure (AtWordPort (Bool × Y))}
theorem test_le (hs : s.Compatible pad H) (d k : ℕ)
    (x : s.X) (i : Fin s.u)
    (f : AtWordPort (Bool × Y) → List (LogEntry (Bool × Y)) → Prop)
    (hf : ∀ p ⦃a b⦄, List.Perm a b → (f p a ↔ f p b)) :
    scan (fresh s.G) s.jobs k (s.rootTasks x i d)
      (fun l => if f (s.clause x i) (l.map s.annotate) then 1 else 0) ≤
    complete (reading pad (s.root pad) H) d (some ((opening d (s.clause x i)).map Prod.snd))
      {l | f (s.clause x i) (labelled frontier (opening d (s.clause x i)) l)} := by
  rw [← initial_jobs]
  exact observable s.l s.r Prod.fst s.matchCount s.L s.R pad (s.root pad) H d k
    (s.rootTasks x i d) (fresh s.G) (s.row hs) (fresh_flip s.G)
    (f (s.clause x i)) (hf _)

#print axioms test_le
end Frame
end Response.SATModel.EnergyBridge.WindowTrace
end

/- Mixture -/
/-! A common addressed observer for an entire private bank; no
factorization of events at different addresses is assumed. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 250000
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary Schedule
attribute [local instance] listSpace listSingle

theorem ofReal_mean {I : Type} [Fintype I] (μ : Probe.Law I) (f : I → ℝ)
    (h : ∀ i, 0 ≤ f i) : ENNReal.ofReal (avg μ f) =
      ∑ i, ENNReal.ofReal (μ.w i) * ENNReal.ofReal (f i) := by
  rw [avg,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (μ.nonneg i) (h i))]
  exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (μ.nonneg i)

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y) (d L : ℕ)
  (g : s.X → Fin s.u → EncodedEvents (NominalEvent s.X s.u) L → ℝ)
  (h0 : ∀ x j a, 0 ≤ g x j a) (h1 : ∀ x j a, g x j a ≤ 1)
  (hL : 3 * (max 3 (s.u*3)+1)^(d+1) ≤ L)
  {I : Type} [Fintype I] (μ : Probe.Law I)
  (f : I → AtWordPort (Bool × Y) → List (LogEntry (Bool × Y)) → Prop)
  (hf : ∀ i p ⦃a b⦄, List.Perm a b → (f i p a ↔ f i p b))
  {pad : Bool × Y} {H : Bool → Bool × Y → Measure (AtWordPort (Bool × Y))}
  (hs : s.Compatible pad H)

abbrev rootLaw := macroMarkLaw s.G.q (fun (x : s.X) (i : Fin s.u) => (x,i))
abbrev demand (w : s.X × Fin s.u) := readRun s.G s.names L (nominalClauseRoot w.1 w.2 d)
    (g w.1 w.2) L []

def Dominates : Prop := ∀ x j (l : List (Inquiry s.X s.u × SideMark s.X s.u)),
    Live (fresh s.G) s.jobs (s.rootTasks x j d) l → l.length ≤ L →
    g x j (padded L (l.map (fun r => .got r.2))) ≤
      avg μ (fun i => if f i (s.clause x j) (l.map s.annotate) then 1 else 0)

def target (p : AtWordPort (Bool × Y)) (i : I) : ℝ≥0∞ :=
  complete (reading pad (s.root pad) H) d (some ((opening d p).map Prod.snd))
    {l | f i p (labelled frontier (opening d p) l)}

include h0 h1 hL hf hs in
theorem demand_le (h : s.Dominates d L g μ f) (w : s.X × Fin s.u) :
    ENNReal.ofReal (s.demand d L g w) ≤
      ∑ i, ENNReal.ofReal (μ.w i) * s.target (pad:=pad) (H:=H) d f (s.clause w.1 w.2) i := by
  have ht : (s.rootTasks w.1 w.2 d).map Prod.snd = nominalClauseRoot w.1 w.2 d := by
    simp [rootTasks,askChild,Function.comp_def]
  have hc : cost ((s.rootTasks w.1 w.2 d).map Prod.snd) ≤ L := by
    rw [ht,cost_root]
    exact hL
  let test := fun i (l : List (Inquiry s.X s.u × SideMark s.X s.u)) =>
    if f i (s.clause w.1 w.2) (l.map s.annotate) then (1:ℝ≥0∞) else 0
  let wr := fun i => ENNReal.ofReal (μ.w i)
  unfold demand
  rw [scan_eq s.G s.names L (nominalClauseRoot w.1 w.2 d) (g w.1 w.2) s.jobs s.job_children (h0 w.1 w.2) (h1 w.1 w.2) L [] (by simp)
    _ ht.symm hc]
  refine le_trans (scan_mono (fresh s.G) s.jobs L (s.rootTasks w.1 w.2 d)
    (g:=fun l => ∑ i, wr i * test i l) ?_) ?_
  · intro l hl hlen
    refine le_trans (ENNReal.ofReal_le_ofReal (h w.1 w.2 l hl hlen)) ?_
    rw [ofReal_mean _ _ (fun i => by split <;> simp)]
    exact Finset.sum_le_sum fun i _ => by simp [test,wr,apply_ite ENNReal.ofReal]
  · rw [scan_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (s.test_le hs d L w.1 w.2 (f i) (hf i)) bot_le

include h0 h1 hL hf hs in
theorem root_bound (h : s.Dominates d L g μ f)
    (hprob : ∀ b a, IsProbabilityMeasure (H b a)) :
    factoryIdealRootProbe (s.sampled s.G) s.names L d g ≤
      avg μ (fun i => (complete (reading pad (s.root pad) H) d none).real (observe d (f i))) := by
  have hp := complete_probability (reading pad (s.root pad) H) d
    (reading_prob _ _ _ (by infer_instance) hprob)
  have hn (w : s.X × Fin s.u) : 0 ≤ s.demand d L g w :=
    rr_nonneg s.G s.names L (nominalClauseRoot w.1 w.2 d)
      (g w.1 w.2) (h0 w.1 w.2) (h1 w.1 w.2) L []
  have he : factoryIdealRootProbe (s.sampled s.G) s.names L d g =
      avg s.rootLaw (s.demand d L g) := by
    unfold rootLaw macroMarkLaw
    rw [avg_mix]
    simp only [avg_push]
    rfl
  rw [he]
  apply (ENNReal.ofReal_le_ofReal_iff (Probe.nonneg _ (fun _ => measureReal_nonneg))).mp
  rw [ofReal_mean _ _ hn,ofReal_mean _ _ (fun _ => measureReal_nonneg)]
  refine le_trans (Finset.sum_le_sum (fun w _ =>
    mul_le_mul_of_nonneg_left (s.demand_le d L g h0 h1 hL μ f hf hs h w) bot_le)) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [reading_root]
  let H₀ := fun p => s.target (pad:=pad) (H:=H) d f p i
  change _ ≤ _ * ∑' p, s.root pad {p} * H₀ p
  have ht : (∑' p, s.root pad {p} * H₀ p) =
      ∑ w, ENNReal.ofReal (s.rootLaw.w w) * H₀ (s.clause w.1 w.2) := by
    rw [← s.root_draw,marked_draw_unfold,tsum_fintype]
  rw [ht,mul_sum]
  exact (Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _).le

#print axioms demand_le
#print axioms root_bound
end Frame
end Response.SATModel.EnergyBridge.WindowTrace
end

/- Post -/
/-! Event transport for a *joint* clock bank. Decoding commutes
with exploration even on transcripts of probability zero. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 180000
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary Schedule
attribute [local instance] listSpace listSingle

namespace Post
variable {A B : Type} (f : A → B)

def vis (a : Visit A) : Visit B := (a.1,a.2.1,f a.2.2.1,a.2.2.2)
def entry (x : LogEntry A) : LogEntry B := (vis f x.1,projectWordPort f x.2)
def pull (T : AtWordPort B → List (LogEntry B) → Prop)
    (p : AtWordPort A) (l : List (LogEntry A)) := T (projectWordPort f p) (l.map (entry f))

theorem open_map (d : ℕ) (p : AtWordPort A) :
    opening d (projectWordPort f p) = (opening d p).map (vis f) := by
  simp only [opening,off,projectWordPort,rawRead,List.map_map,Function.comp_def,nameSlot,vis]
  rfl

theorem frontier_map (v : Visit A) (p : AtWordPort A) :
    frontier (vis f v) (projectWordPort f p) = (frontier v p).map (vis f) := by
  unfold frontier
  change (if v.2.2.2 = 0 then _ else _) = _
  split
  · rfl
  · simp only [off,projectWordPort,rawRead,List.map_map,Function.comp_def,nameSlot,vis]
    rfl

theorem labelled_map (v : List (Visit A)) (w : List (AtWordPort A)) :
    labelled frontier (v.map (vis f)) (w.map (projectWordPort f)) =
      (labelled frontier v w).map (entry f) := by
  induction w generalizing v with
  | nil => cases v <;> simp [labelled]
  | cons p w ih =>
    cases v with
    | nil => simp [labelled]
    | cons a u =>
      rw [List.map_cons,List.map_cons,labelled,labelled,frontier_map,
        ← List.map_append,ih,List.map_cons]
      rfl

theorem observe_map (d : ℕ) (T : AtWordPort B → List (LogEntry B) → Prop) :
    (List.map (projectWordPort f)) ⁻¹' (observe d T) = observe d (pull f T) := by
  ext w
  cases w with
  | nil => rfl
  | cons p w =>
    simp only [Set.mem_preimage,observe,Set.mem_ofPred_eq,List.map_cons,open_map,labelled_map,pull]

theorem observe_prob [Countable A] (d : ℕ) (T : AtWordPort B → List (LogEntry B) → Prop)
    (P : Measure (List (AtWordPort A))) :
    (P.map (List.map (projectWordPort f))).real (observe d T) = P.real (observe d (pull f T)) := by
  rw [Measure.real,Measure.real,Measure.map_apply (measurable_of_countable _) (by trivial),observe_map]

#print axioms observe_prob
end Post
end Response.SATModel.EnergyBridge.WindowTrace
end

/- Factory -/
/-! Lift a family of actual addressed tests to an eventual repair
bound on the corrected sampler; both competing probes use the same
private clock law. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 255000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary Schedule
attribute [local instance] listSpace listSingle

namespace Frame
variable {Y B : Type} [Fintype Y] (s : Frame Y)
  (δ : UnitInterval) (caps : List ℕ) (L : ℕ)
  (hard : s.X → Fin (Fintype.card s.V) → Option Bool) (decode : Bool × Y → B)
  {I : Type} [Fintype I] (μ : Probe.Law I)
  (f : I → AtWordPort B → List (LogEntry B) → Prop)
  (hf : ∀ i p ⦃a b⦄, List.Perm a b → (f i p a ↔ f i p b))
  {pad : Bool × Y} {H : Bool → Bool × Y → Measure (AtWordPort (Bool × Y))}
  (hs : s.Compatible pad H) (hprob : ∀ b a, IsProbabilityMeasure (H b a))

include hf hs hprob in
theorem eventual_repair (η : ℝ) (hη : 0 < η)
    (hL : 3 * (max 3 (s.u*3)+1)^(2*caps.sum+3) ≤ L)
    (dom : s.Dominates (2*caps.sum+2) L (codedPacketRepairProbe s.names hard δ caps L)
      μ (fun i => Post.pull decode (f i))) :
    ∀ᶠ t : ℕ in atTop, (s.sampled s.G).repairs t ≤ (density+1) *
      (avg μ (fun i =>
        ((complete (reading pad (s.root pad) H) (2*caps.sum+2) none).map
          (List.map (projectWordPort decode))).real (observe (2*caps.sum+2) (f i))) + η) := by
  filter_upwards [factory_repairs_eventual_le_ideal density_pos s.G s.names s.fit hard δ caps L η hη hL]
    with t ht
  apply ht.trans
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by have := density_pos; positivity)
  simp only [Post.observe_prob]
  exact s.root_bound (2*caps.sum+2) L (codedPacketRepairProbe s.names hard δ caps L)
    (fun x j z => (packetRepairProbe_range s.names hard δ caps L x j (decodeEvents L z)).1)
    (fun x j z => (packetRepairProbe_range s.names hard δ caps L x j (decodeEvents L z)).2)
    hL μ (fun i => Post.pull decode (f i)) (fun i p _ _ e => hf i _ (e.map _)) hs dom hprob

#print axioms eventual_repair
end Frame

theorem fit_repair (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ) (pad : X d) (m D N : ℕ)
    [NeZero (MacroN d e m N)] (h : ActualProfileSlack d D N (keepReport d e m))
    (δ : UnitInterval) (caps : List ℕ) (η : ℝ) (hη : 0 < η) :
    let s := fittedFrame d D N (keep_meas d e m) h
    ∀ (L : ℕ) (hard : s.X → Fin (Fintype.card s.V) → Option Bool)
      {I : Type} [Fintype I] (μ : Probe.Law I)
      (f : I → AtWordPort (X d) → List (LogEntry (X d)) → Prop),
      (∀ i p ⦃a b⦄, List.Perm a b → (f i p a ↔ f i p b)) →
      3 * (max 3 (s.u*3)+1)^(2*caps.sum+3) ≤ L →
      s.Dominates (2*caps.sum+2) L (codedPacketRepairProbe s.names hard δ caps L)
        μ (fun i => Post.pull (unkeep d e pad m) (f i)) →
      ∀ᶠ t : ℕ in atTop, (Redraw.factory newDraw d e m D N h).repairs t ≤ (density+1) *
        (avg μ (fun i => (decodedInteger d e pad (2*caps.sum+2) m D N).real
          (observe (2*caps.sum+2) (f i))) + η) := by
  intro s L hard I fi μ f hf hL dom
  have hp (b : Bool) (a : Bool × Payload m) :
      IsProbabilityMeasure (roundedChild d D (keepReport d e m) (keep d e m pad) N b a) := by
    cases b <;> unfold roundedChild <;> infer_instance
  have hR := s.eventual_repair δ caps L hard (unkeep d e pad m) μ f hf
    (fitted_compatible d D N (keep_meas d e m) h (keep d e m pad)) hp η hη hL dom
  have he : s.root (keep d e m pad) = roundedRoot d (keepReport d e m) (keep d e m pad) N :=
    fitted_root d D N (keep_meas d e m) h (keep d e m pad)
  rw [he] at hR
  exact hR

#print axioms fit_repair
end Response.SATModel.EnergyBridge.WindowTrace
end
