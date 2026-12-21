module

public import SATEnergyFixedWindowAtlas
@[expose] public section

/- Layout -/
/- Join -/
/-! A physical table can be read without disintegrating with respect to
its (infinite) code. Address collisions are impossible, even off support. -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 220000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Coding
open RepairClockInput
attribute [local instance] listSpace listSingle
variable (g : Coding)

theorem v_length (v : Vtx) : (g.vv v).length = 2*v.2.length+1 := by
  rcases v with ⟨i,u⟩
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u z ih =>
    rcases z with ⟨s,j,b⟩
    rw [g.vv_child (i,u) s j b,cc]
    simp only [List.length_cons,List.length_append,List.length_nil] at ih ⊢
    omega

theorem separated (v : Vtx) (c : Cl) : g.vv v ≠ g.cc c := by
  intro h
  have hl := congrArg List.length h
  rw [v_length] at hl
  rcases c with _|⟨w,s,j⟩
  · simp [cc] at hl
  · rw [cc,List.length_cons,v_length] at hl;omega

abbrev Index := Vtx ⊕ Cl
def locate : Index → Address := Sum.elim g.vv g.cc

theorem distinct : Function.Injective g.locate := by
  rintro (a|b) (c|d) h
  · exact congrArg Sum.inl (g.vv_injective h)
  · exact (g.separated a d h).elim
  · exact (g.separated c b h.symm).elim
  · exact congrArg Sum.inr (g.cc_injective h)

def read (W : Index → Word) (a : Address) : Word :=
  if h : ∃ i, g.locate i = a then W h.choose else W (.inr none)

theorem at_index (W : Index → Word) (i : Index) : g.read W (g.locate i) = W i := by
  have h : ∃ j, g.locate j = g.locate i := ⟨i,rfl⟩
  rw [read,dite_eq_left h,g.distinct h.choose_spec]

theorem read_v (W : Index → Word) (v : Vtx) : g.read W (g.vv v) = W (.inl v) :=
  g.at_index W (.inl v)
theorem read_c (W : Index → Word) (c : Cl) : g.read W (g.cc c) = W (.inr c) :=
  g.at_index W (.inr c)

variable {Ω : Type} [MeasurableSpace Ω] (G : Ω → Coding)

theorem vv_measurable (hs : ∀ v a, Measurable (fun w => (G w).sockets v a))
    (hp : ∀ c i, Measurable (fun w => (G w).slots c i)) (v : Vtx) :
    Measurable (fun w => (G w).vv v) := by
  rcases v with ⟨i,u⟩
  induction u using List.reverseRecOn with
  | nil => exact (measurable_of_countable (fun z : Fin 3 => [z.val])).comp (hp none i)
  | append_singleton u z ih =>
    rcases z with ⟨s,j,b⟩
    simp_rw [vv_child (G _) (i,u) s j b,cc]
    exact (measurable_of_countable (fun z : Fin 3 × ℕ × Address =>
      z.1.val :: z.2.1 :: z.2.2)).comp
      ((hp (some ((i,u),s,j)) (if b then 2 else 1)).prodMk ((hs (i,u) (s,j)).prodMk ih))

theorem read_measurable (W : Ω → Index → Word)
    (hs : ∀ v a, Measurable (fun w => (G w).sockets v a))
    (hp : ∀ c i, Measurable (fun w => (G w).slots c i))
    (hw : ∀ i, Measurable (fun w => W w i)) :
    Measurable (fun w => (G w).read (W w)) := by
  have ha (i : Index) : Measurable (fun w => (G w).locate i) := by
    rcases i with v|(_|⟨v,s,j⟩)
    · exact vv_measurable G hs hp v
    · exact measurable_const (a:=[])
    · exact (measurable_of_countable (fun z : ℕ × Address => z.1::z.2)).comp
        ((hs v (s,j)).prodMk (vv_measurable G hs hp v))
  apply Measurable.of_eval
  intro a
  apply measurable_to_countable'
  intro y
  have he : (fun w => (G w).read (W w) a) ⁻¹' {y} =
      {w | (∃ i, (G w).locate i = a ∧ W w i = y) ∨
        ((¬ ∃ i, (G w).locate i = a) ∧ W w (.inr none) = y)} := by
    ext w
    change (G w).read (W w) a = y ↔ _
    constructor
    · intro h
      by_cases h' : ∃ i, (G w).locate i = a
      · exact Or.inl ⟨h'.choose,h'.choose_spec,by rw [read,dite_eq_left h'] at h; exact h⟩
      · exact Or.inr ⟨h',by rw [read,dite_eq_right h'] at h; exact h⟩
    rintro (⟨i,rfl,hi⟩|⟨h,hi⟩)
    · exact ((G w).at_index (W w) i).trans hi
    · rw [read,dite_eq_right h,hi]
  rw [he]
  apply Measurable.setOf
  exact (Measurable.exists fun i => ((ha i).eq measurable_const).and
    ((hw i).eq measurable_const)).or ((Measurable.exists fun i =>
      (ha i).eq measurable_const).not.and ((hw _).eq measurable_const))

#print axioms read_measurable
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Coding
end

/- Orders -/
/-! Physical variable slot orders include the incoming port; the outgoing
addresses extend the valid part of this order injectively off support. -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput

abbrev Arm (N : Bool → ℕ) := Σ b, Fin (N b)
abbrev Order (N : Bool → ℕ) := Option (Arm N) ≃ Fin (N false + N true + 1)

namespace Order
variable {N : Bool → ℕ} (e : Order N)
def tell (t : Bool × ℕ) : ℕ :=
  if h : t.2 < N t.1 then (e (some ⟨t.1,⟨t.2,h⟩⟩)).val
  else N false + N true + 1 + Encodable.encode t

theorem good (s : Bool) (j : ℕ) (h : j<N s) :
    tell e (s,j) = (e (some ⟨s,⟨j,h⟩⟩)).val := by
  rw [tell,dite_eq_left (show (s,j).2<N (s,j).1 from h)]

theorem tell_inj : Function.Injective (tell e) := by
  intro a b
  unfold tell
  split_ifs with ha hb hb
  · intro h
    have eq := Option.some.inj (e.injective (Fin.ext h))
    exact congrArg (fun z : Arm N => (z.1,z.2.val)) eq
  · have hh := (e (some ⟨a.1,⟨a.2,ha⟩⟩)).isLt
    omega
  · have hh := (e (some ⟨b.1,⟨b.2,hb⟩⟩)).isLt
    omega
  · exact fun h => Encodable.encode_injective (Nat.add_left_cancel h)
def ports : (Bool × ℕ) ↪ ℕ := ⟨tell e,tell_inj e⟩

def assemble (f : Option (Arm N) → X 0) : Word :=
  ⟨⟨_, fun i => f (e.symm i)⟩,e none⟩
theorem enters (f : Option (Arm N) → X 0) : arrival (assemble e f) = f none :=
  congrArg f (e.symm_apply_apply none)

theorem leaves (f : Option (Arm N) → X 0) (k : ℕ) (y : X 0) :
    free (assemble e f) false k y ↔
      ∃ (s : Bool) (j : Fin (N s)), k = ports e (s,j.val) ∧ y=f (some ⟨s,j⟩) := by
  constructor
  · rintro ⟨i,hi,rfl,rfl⟩
    change ∃ (s : Bool) (j : Fin (N s)), i.val = tell e (s,j.val) ∧
      f (e.symm i) = f (some ⟨s,j⟩)
    have hne : i ≠ e none := hi.resolve_left Bool.false_ne_true
    rcases hx : e.symm i with _|⟨s,j⟩
    · exact (hne ((e.symm_apply_eq.mp hx))).elim
    exact ⟨s,j,(congrArg Fin.val (e.symm_apply_eq.mp hx)).trans
      (good e s j j.isLt).symm,rfl⟩
  · rintro ⟨s,j,rfl,rfl⟩
    exact ⟨e (some ⟨s,j⟩),Or.inr (fun h => (Option.some_ne_none _ (e.injective h))),
      good e s j j.isLt,congrArg f (e.symm_apply_apply _).symm⟩
end Order

def clause (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → X 0) : Word :=
  ⟨⟨3,fun i => f (σ.symm i)⟩,σ 0⟩

theorem clause_free (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → X 0) (c : Cl) (k : ℕ) (y : X 0) :
    free (clause σ f) (decide (c=none)) k y ↔
      ∃ i, downPort c i ∧ k=(σ i).val ∧ y=f i := by
  constructor
  · rintro ⟨i,hi,rfl,rfl⟩
    refine ⟨σ.symm i,?_,congrArg Fin.val (σ.apply_symm_apply i).symm,rfl⟩
    rcases hi with h|h
    · exact Or.inl (of_decide_eq_true h)
    exact Or.inr fun he => h (σ.symm_apply_eq.mp (Fin.ext he))
  rintro ⟨i,hi,rfl,rfl⟩
  refine ⟨σ i,?_,rfl,congrArg f (σ.symm_apply_apply _).symm⟩
  rcases hi with h|h
  · exact Or.inl (decide_eq_true h)
  exact Or.inr fun he => h (congrArg Fin.val (σ.injective he))

#print axioms Order.leaves
#print axioms clause_free
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end

/- Make -/
/-! Build a splice for *every* choice of local orders and frames. The two
bits on an incidence are the two true messages in the scene. -/
noncomputable section
open scoped Classical
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 220000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput

structure Layout (x : RootClauseScene) where
  orient : Vtx → Bool
  order : ∀ v : Vtx, Order (rootChildCount x.1 v)
  perm : Cl → Equiv.Perm (Fin 3)

namespace Layout
variable {x : RootClauseScene} (d : Layout x)

def code : Coding := ⟨d.orient,fun v => Order.ports (d.order v),d.perm⟩

/-- Arriving from a variable: its own message and the other two
variables' joint message, as seen from the head. -/
def head (v : Vtx) : X 0 :=
  (frameGauge (d.orient v) true,(defaultSignedEdge 0).2.1,
   warningRead (tripleMarkAt x.2 v.1) v.2,decide (sceneIncoming x v))
def forward (v : Vtx) (s : Bool) : Prop :=
  if s then sceneIncoming x v ∨ upwardHitFrom (tripleMarkAt x.2 v.1) v.2 false
       else upwardHitFrom (tripleMarkAt x.2 v.1) v.2 true

def extra (v : Vtx) (s : Bool) (j : ℕ) : X 0 :=
  (frameGauge (d.orient v) (!s),(defaultSignedEdge 0).2.1,
   decide (forward (x:=x) v s),decide (pairAt x v s j))

def varWord (v : Vtx) : Option (Arm (rootChildCount x.1 v)) → X 0
  | none => d.head v
  | some ⟨s,j⟩ => d.extra v s j.val

def clWord (c : Cl) (i : Fin 3) : X 0 :=
  match c with
  | none => d.head (vtx none i)
  | some (v,s,j) => if i.val=0 then d.extra v s j else d.head (vtx (some (v,s,j)) i)

def nodes : Coding.Index → Word :=
  Sum.elim (fun v => Order.assemble (d.order v) (d.varWord v))
    (fun c => clause (d.perm c) (d.clWord c))
def table : Dict := d.code.read d.nodes

theorem root_arity : (d.table []).1.1 = 3 := by
  change (d.code.read d.nodes (d.code.cc none)).1.1=3
  rw [Coding.read_c]
  rfl

theorem receive (v : Vtx) : arrival (d.table (d.code.vv v)) = d.head v := by
  rw [table,Coding.read_v]
  exact Order.enters _ _

theorem send (v : Vtx) (s : Bool) (j : ℕ) :
    arrival (d.table (d.code.cc (some (v,s,j)))) = d.extra v s j := by
  rw [table,Coding.read_c]
  let c : Cl := some (v,s,j)
  exact congrArg (d.clWord c) ((d.perm c).symm_apply_apply 0)

theorem incident : Incident d.code x d.table := by
  constructor
  · intro v _; rw [d.receive];rfl
  · intro v _; rw [d.receive];exact decide_eq_true_iff
  · intro v s j _; rw [d.send];rfl
  · intro v s j _; rw [d.send];exact decide_eq_true_iff
  intro v _ k y
  simp_rw [d.send]
  rw [table,Coding.read_v]
  change free (Order.assemble (d.order v) (d.varWord v)) _ _ _ ↔ _
  rw [Order.leaves]
  constructor
  · rintro ⟨s,j,hk,hy⟩
    exact ⟨s,j.val,j.isLt,hk,hy⟩
  rintro ⟨s,j,hj,hk,hy⟩
  exact ⟨s,⟨j,hj⟩,hk,hy⟩

theorem clWord_down (c : Cl) (i : Fin 3) (h : downPort c i) :
    d.clWord c i = d.head (vtx c i) := by
  rcases c with _|⟨v,s,j⟩
  · rfl
  rw [clWord,ite_eq_right (h.resolve_left (Option.some_ne_none _))]

theorem complete (hx : sceneMatches x) : Splice d.code x d.table := by
  refine ⟨fun n => ⟨fun v hv => d.incident.var_sign v hv.1,
      fun v hv => d.incident.read_hard hx v hv.1,
      fun v s j hc => d.incident.cl_sign v s j hc.1,?_⟩,?_,d.incident.arms⟩
  · intro c _ _
    rw [table,Coding.read_c];rfl
  intro c _ k y
  simp_rw [d.receive]
  rw [table,Coding.read_c]
  change free (clause (d.perm c) (d.clWord c)) (decide (c=none)) k y ↔ _
  rw [clause_free]
  apply exists_congr
  intro i
  exact and_congr_right fun hi => by rw [d.clWord_down c i hi];rfl

#print axioms complete
end Layout
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end
