module

public import SATEnergyFixedWindowDepth
@[expose] public section

/- CanopyLedger -/
/- Tree -/
/- Geometry -/
/- Coding -/
/-! Coordinates chosen before private clocks. Each orientation and each
permutation may depend on the marked scene. The coding on child ports
need only agree on genuine clauses. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 260000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput Schedule

abbrev Vtx := PhysicalRootVariable
abbrev Cl := PhysicalRootClause

structure Coding where
  frame : Vtx → Bool
  sockets : Vtx → (Bool × ℕ) ↪ ℕ
  slots : Cl → Equiv.Perm (Fin 3)

namespace Coding
variable (g : Coding)
def step (z : TapeAddress × Address) (a : HalfAddress) (i : Fin 3) :
    TapeAddress × Address :=
  let v : Vtx := (i,z.1)
  let u := g.slots (some (v,a.1,a.2.1)) (if a.2.2 then 2 else 1)
  (z.1 ++ [a],u.val :: g.sockets v (a.1,a.2.1) :: z.2)

def path (i : Fin 3) (u : TapeAddress) :=
  u.foldl (fun z a => g.step z a i) ([],[(g.slots none i).val])

theorem path_fst (i : Fin 3) (u : TapeAddress) : (g.path i u).1=u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u z ih =>
    rw [path,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact congrArg (· ++ [z]) ih

def vv (v : Vtx) : Address := (g.path v.1 v.2).2
def cc : Cl → Address
  | none => []
  | some (v,s,j) => g.sockets v (s,j) :: g.vv v

theorem vv_child (v : Vtx) (s : Bool) (j : ℕ) (b : Bool) :
    g.vv (v.1,v.2++[(s,j,b)]) =
      (g.slots (some (v,s,j)) (if b then 2 else 1)).val :: g.cc (some (v,s,j)) := by
  rw [vv,path,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (g.step (g.path v.1 v.2) (s,j,b) v.1).2 = _
  simp only [step,path_fst,Prod.mk.eta]
  rfl

theorem vv_injective : Function.Injective g.vv := by
  rintro ⟨i,u⟩ ⟨j,w⟩
  induction u using List.reverseRecOn generalizing j w with
  | nil =>
    induction w using List.reverseRecOn with
    | nil =>
      intro h
      have eq : [(g.slots none i).val] = [(g.slots none j).val] := h
      obtain rfl := (g.slots none).injective (Fin.ext (List.cons.inj eq).1)
      rfl
    | append_singleton w a _ =>
      obtain ⟨s,k,t⟩ := a
      rw [g.vv_child (j,w) s k t]
      intro h
      have hh := (List.cons.inj (show [(g.slots none i).val] = _ from h)).2
      simp [cc] at hh
  | append_singleton u a ih =>
    obtain ⟨s,k,t⟩ := a
    rw [g.vv_child (i,u) s k t]
    induction w using List.reverseRecOn with
    | nil =>
      intro h
      have hh := (List.cons.inj (show _ = [(g.slots none j).val] from h)).2
      simp [cc] at hh
    | append_singleton w b _ =>
      obtain ⟨s',k',t'⟩ := b
      rw [g.vv_child (j,w) s' k' t',cc,cc]
      intro h
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      obtain ⟨h₂,h₃⟩ := List.cons.inj h₂
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ih j w h₃)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((g.sockets (i,u)).injective h₂)
      have ht := (g.slots (some ((i,u),s,k))).injective (Fin.ext h₁)
      cases t <;> cases t' <;> simp_all

theorem cc_injective : Function.Injective g.cc := by
  rintro (_|⟨v,s,k⟩) (_|⟨w,b,j⟩) h
  · rfl
  · simp [cc] at h
  · simp [cc] at h
  rw [cc,cc] at h
  obtain ⟨h₁,h₂⟩ := List.cons.inj h
  obtain rfl := g.vv_injective h₂
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((g.sockets v).injective h₁)
  rfl

def root (c : Cl) (i : Fin 3) : Edge :=
  ((g.cc c,g.slots c i),(g.vv (namedRootPort c i).1,
    frameGauge (g.frame (namedRootPort c i).1) (namedRootPort c i).2))

def hard (x : RootClauseScene) (v : Vtx) : Mark :=
  (g.vv v,(sceneHardMark x v).map (frameGauge (g.frame v)))

def Records (x : RootClauseScene) (n : ℕ) (l : Trace) : Prop :=
  (∀ e, e ∈ l.map edge ↔ ∃ c i, rootClauseExists x.1 c ∧ generation c ≤ n+1 ∧ e=g.root c i) ∧
  (∀ m, m ∈ l.filterMap mark ↔ ∃ v, rootVariableExists x.1 v ∧ v.2.length ≤ n+1 ∧ m=g.hard x v)

theorem records_fit (x : RootClauseScene) (caps : List ℕ) (l : Trace)
    (hr : g.Records x caps.sum l) (hu : ∀ z ∈ l, z.1.1.tail ∈ addresses l) :
    Fits caps x l := by
  have used (z) (hz : z ∈ l) : (edge z).1.1 ∈ addresses l ∧ (edge z).2.1 ∈ addresses l := by
    have hm : z.1.1 ∈ addresses l := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    unfold edge
    split
    · exact ⟨hm,hu z hz⟩
    exact ⟨hu z hz,hm⟩
  apply fits_of_sketch
  refine { frame := fun v => g.frame v.val
           vars := ⟨fun v => g.vv v.val, fun _ _ h => Subtype.ext (g.vv_injective h)⟩
           clauses := ⟨fun c => g.cc c.val, fun _ _ h => Subtype.ext (g.cc_injective h)⟩
           slots := fun c => g.slots c.val
           usedV := ?_
           usedC := ?_
           edge_iff := ?_
           hard_iff := ?_
           root := rfl }
  · intro v
    obtain ⟨hv,hd⟩ := (true_variables x caps v.val).1 v.property
    have hm := (hr.2 _).2 ⟨v.val,hv,hd,rfl⟩
    obtain ⟨z,hz,hzm⟩ := List.mem_filterMap.mp hm
    unfold mark at hzm
    split at hzm
    · contradiction
    have eq := congrArg Prod.fst (Option.some.inj hzm)
    change g.vv v.val ∈ _
    rw [show g.vv v.val = z.1.1 from eq.symm]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  · intro c
    obtain ⟨hc,hd⟩ := (true_member x caps c.val).1 c.property
    obtain ⟨z,hz,he⟩ := List.mem_map.mp ((hr.1 _).2 ⟨c.val,0,hc,hd,rfl⟩)
    have hh := (used z hz).1
    rw [he] at hh
    exact hh
  · intro e
    rw [hr.1]
    constructor
    · rintro ⟨c,j,hc,hd,rfl⟩
      exact ⟨⟨c,(true_member _ _ _).2 ⟨hc,hd⟩⟩,j,rfl⟩
    rintro ⟨c,j,rfl⟩
    obtain ⟨hc,hd⟩ := (true_member x caps c.val).1 c.property
    exact ⟨c.val,j,hc,hd,rfl⟩
  · intro m
    rw [hr.2]
    constructor
    · rintro ⟨v,hv,hd,rfl⟩
      exact ⟨⟨v,(true_variables _ _ _).2 ⟨hv,hd⟩⟩,rfl⟩
    rintro ⟨v,rfl⟩
    obtain ⟨hv,hd⟩ := (true_variables x caps v.val).1 v.property
    exact ⟨v.val,hv,hd,rfl⟩

#print axioms records_fit
end Coding
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end

/- Ledger -/
/-! A local ledger check is enough. Records do not need to be
enumerated, sorted or related by an explicit reindexing theorem.
The parent of a child is recovered by removing its first slot. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 180000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput Schedule

abbrev Word := AtWordPort (X 0)
abbrev Row := LogEntry (X 0)
abbrev Job := Visit (X 0)

theorem push_children (r : ℕ) (a : Job) (q : List Job) (p : Word) :
    expand r (some (a.2::q.map Prod.snd)) p =
      some ((q ++ frontier a p).map Prod.snd) := by
  obtain ⟨u,b,x,d⟩ := a
  cases d <;> simp [expand,frontier,off,children,nameSlot,Function.comp_def]

theorem sequence (r : ℕ) (a : List Job) (l : PlainWindow 0)
    (ht : terminal r (some (a.map Prod.snd)) l) :
    Live (fun _ _ => 1) frontier a (labelled frontier a l) := by
  induction l generalizing a with
  | nil =>
    simp [terminal] at ht
    subst a
    exact Live.nil
  | cons z l ih =>
    rcases a with _|⟨u,a⟩
    · exact (ht.1 rfl).elim
    rw [terminal,List.map_cons,push_children] at ht
    exact .cons one_ne_zero (ih _ ht.2)

theorem parents (r : ℕ) (p : Word) (l : PlainWindow 0) (ht : terminal r none (p::l)) :
    let t := labelled frontier (opening r p) l
    ∀ a, a ∈ t.map Prod.fst ↔ a ∈ opening r p ∨ ∃ z ∈ t, a ∈ frontier z.1 z.2 := by
  rw [terminal,initial] at ht
  intro t a
  rw [(sequence _ _ _ ht.2).ledger,List.mem_append,List.mem_flatMap]

theorem ancestor (a : Job) (p : Word) (u : Job) (hu : u ∈ frontier a p) :
    u.1.tail = a.1 ∧ u.1.length = a.1.length + 1 := by
  unfold frontier at hu
  split at hu
  · contradiction
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨rfl,rfl⟩

theorem prefix_closed (r : ℕ) (p : Word) (l : PlainWindow 0) (ht : terminal r none (p::l)) :
    let t := labelled frontier (opening r p) l
    ∀ z ∈ t, z.1.1.tail ∈ addresses t := by
  intro t z hz
  rcases (parents _ _ _ ht z.1).1 (List.mem_map.mpr ⟨z,hz,rfl⟩) with hh|⟨w,hw,ha⟩
  · obtain ⟨u,_,hu⟩ := List.mem_map.mp hh
    rw [← hu]
    exact List.mem_cons_self
  rw [(ancestor _ _ _ ha).1]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

abbrev Dict := Address → Word
def Closed (r : ℕ) (p : Word) (f : Dict) (S : Set Row) : Prop :=
  ∀ z, z ∈ S ↔ z.2 = f z.1.1 ∧ (z.1 ∈ opening r p ∨ ∃ w ∈ S, z.1 ∈ frontier w.1 w.2)

theorem closed_unique (r : ℕ) (p : Word) (f : Dict) {S T : Set Row}
    (hS : Closed r p f S) (hT : Closed r p f T) : S = T := by
  ext z
  suffices ∀ j : ℕ, ∀ z : Row, z.1.1.length < j → (z ∈ S ↔ z ∈ T) from
    this _ z (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => intro z hz;omega
  | succ j ih =>
    intro z hz
    rw [hS,hT]
    apply and_congr_right
    intro _
    apply or_congr_right
    refine exists_congr fun w => ?_
    constructor
    · rintro ⟨hw,hz'⟩
      have hh := (ancestor _ _ _ hz').2
      exact ⟨(ih w (by omega)).1 hw,hz'⟩
    rintro ⟨hw,hz'⟩
    have hh := (ancestor _ _ _ hz').2
    exact ⟨(ih w (by omega)).2 hw,hz'⟩

theorem closed_actual (r : ℕ) (p : Word) (f : Dict) (l : PlainWindow 0)
    (ht : terminal r none (p::l)) :
    let t := labelled frontier (opening r p) l
    (∀ z ∈ t, z.2 = f z.1.1) → Closed r p f {z | z ∈ t} := by
  intro t h z
  constructor
  · intro hz
    exact ⟨h z hz,(parents _ _ _ ht z.1).1 (List.mem_map.mpr ⟨z,hz,rfl⟩)⟩
  rintro ⟨hz,hc⟩
  obtain ⟨w,hw,he⟩ := List.mem_map.mp ((parents _ _ _ ht z.1).2 hc)
  have heq : w = z := Prod.ext he ((h _ hw).trans (by rw [he, hz.symm]))
  exact heq ▸ hw

#print axioms closed_unique
#print axioms closed_actual
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end

/- Canopy -/
/-! The child variable associated to a downward slot is always read in
its parent sign; a non-root clause has exactly one upward slot. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 230000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput Schedule

def downPort (c : Cl) (i : Fin 3) : Prop := c = none ∨ i.val ≠ 0
abbrev vtx (c : Cl) (i : Fin 3) := (namedRootPort c i).1
def CanC (x : RootClauseScene) (n : ℕ) (c : Cl) :=
  rootClauseExists x.1 c ∧ generation c ≤ n+1
def CanV (x : RootClauseScene) (n : ℕ) (v : Vtx) :=
  rootVariableExists x.1 v ∧ v.2.length ≤ n+1

theorem down_sign {c : Cl} {i : Fin 3} (h : downPort c i) :
    (namedRootPort c i).2 = true := by
  rcases c with _|⟨v,s,k⟩
  · rfl
  simp [namedRootPort,h.resolve_left (by simp)]

theorem down_address (g : Coding) {c : Cl} {i : Fin 3} (h : downPort c i) :
    g.vv (vtx c i) = (g.slots c i).val :: g.cc c := by
  rcases c with _|⟨v,s,k⟩
  · rfl
  fin_cases i
  · simp [downPort] at h
  · exact g.vv_child v s k false
  exact g.vv_child v s k true

theorem down_vertex {x : RootClauseScene} {n : ℕ} {c : Cl} (i : Fin 3) (h : CanC x n c) :
    CanV x n (vtx c i) := ⟨namedRootPort_exists h.1 i,(depth_port c i).1.trans h.2⟩

theorem from_parent {x : RootClauseScene} {n : ℕ} {v : Vtx} (h : CanV x n v) :
    ∃ c i, CanC x n c ∧ downPort c i ∧ v = vtx c i := by
  obtain ⟨a,u⟩ := v
  induction u using List.reverseRecOn with
  | nil => exact ⟨none,a,⟨trivial,Nat.zero_le _⟩,Or.inl rfl,rfl⟩
  | append_singleton u z _ =>
    obtain ⟨b,k,t⟩ := z
    obtain ⟨ha,hd⟩ := h
    change u++[(b,k,t)] ∈ boundedAddresses (u++[(b,k,t)]).length (tripleBareAt x.1 a) at ha
    change (u++[(b,k,t)]).length ≤ _ at hd
    rw [List.length_append,List.length_singleton] at ha hd
    refine ⟨some ((a,u),b,k),if t then 2 else 1,⟨(append_mem_boundedAddresses _ _ _).1 ha,hd⟩,
      Or.inr ?_,?_⟩
    · cases t <;> decide
    cases t <;> rfl

def atVariable (g : Coding) (n : ℕ) (f : Dict) (v : Vtx) : Row :=
  let q := f (g.vv v)
  ((g.vv v,false,q.1.2 q.2,2*(n+1-v.2.length)), q)

def atClause (g : Coding) (n : ℕ) (f : Dict) (c : Cl) : Row :=
  let q := f (g.cc c)
  ((g.cc c,true,q.1.2 q.2,2*(n+1-generation c)+1), q)

def rows (g : Coding) (x : RootClauseScene) (n : ℕ) (f : Dict) : Set Row :=
  {z | (∃ v, CanV x n v ∧ z = atVariable g n f v) ∨
    ∃ c, CanC x n c ∧ c ≠ none ∧ z = atClause g n f c}

structure Locals (g : Coding) (x : RootClauseScene) (n : ℕ) (f : Dict) : Prop where
  var_sign : ∀ v, CanV x n v →
    let p := f (g.vv v); (p.1.2 p.2).1 = frameGauge (g.frame v) true
  var_mark : ∀ v, CanV x n v →
    hardMarkFromWordHits (visibleHit 0) (f (g.vv v)).1 =
      (sceneHardMark x v).map (frameGauge (g.frame v))
  cl_sign : ∀ v s j, CanC x n (some (v,s,j)) →
    let p := f (g.cc (some (v,s,j))); (p.1.2 p.2).1 = frameGauge (g.frame v) (!s)
  cl_slot : ∀ c, CanC x n c → c ≠ none → (f (g.cc c)).2.val = (g.slots c 0).val

namespace Locals
variable {g : Coding} {x : RootClauseScene} {n : ℕ} {f : Dict}
    (h : Locals g x n f)
include h

theorem var_edge (c : Cl) (i : Fin 3) (hc : CanC x n c) (hi : downPort c i) :
    edge (atVariable g n f (vtx c i)) = g.root c i := by
  have hs := h.var_sign _ (down_vertex i hc)
  change (((g.vv (vtx c i)).tail,port3 ((g.vv (vtx c i)).headD 0)),
    (g.vv (vtx c i),_)) = _
  dsimp only at hs
  erw [hs]
  unfold Coding.root
  rw [down_sign hi]
  change ((_,_), (g.vv (vtx c i),_)) = ((_,_), (g.vv (vtx c i),frameGauge (g.frame (vtx c i)) true))
  rw [down_address _ hi]
  simp

theorem cl_edge (v : Vtx) (s : Bool) (j : ℕ) (hc : CanC x n (some (v,s,j))) :
    edge (atClause g n f (some (v,s,j))) = g.root (some (v,s,j)) 0 := by
  have hs := h.cl_sign v s j hc
  dsimp only at hs
  simp only [edge,atClause,ite_true,h.cl_slot _ hc (by simp),port3_fin,hs]
  rfl

theorem records (l : Trace) (hl : ∀ z, z ∈ l ↔ z ∈ rows g x n f) : g.Records x n l := by
  constructor
  · intro e
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rcases (hl z).1 hz with ⟨v,hv,rfl⟩ | ⟨c,hc,hc',rfl⟩
      · obtain ⟨c,i,hc,hi,rfl⟩ := from_parent hv
        exact ⟨c,i,hc.1,hc.2,h.var_edge _ _ hc hi⟩
      rcases c with _|⟨v,s,j⟩
      · contradiction
      exact ⟨_,0,hc.1,hc.2,h.cl_edge v s j hc⟩
    rintro ⟨c,i,ha,hd,rfl⟩
    have hc : CanC x n c := ⟨ha,hd⟩
    by_cases hi : downPort c i
    · exact ⟨_,(hl _).2 (Or.inl ⟨_,down_vertex i hc,rfl⟩),h.var_edge _ _ hc hi⟩
    rcases c with _|⟨v,s,j⟩
    · exact (hi (Or.inl rfl)).elim
    have he : i=0 := Fin.ext (by simpa [downPort] using hi)
    subst i
    exact ⟨_,(hl _).2 (Or.inr ⟨_,hc,by simp,rfl⟩),h.cl_edge _ _ _ hc⟩
  intro m
  rw [List.mem_filterMap]
  have hm (v) (hv : CanV x n v) : mark (atVariable g n f v) = some (g.hard x v) := by
    simp [mark,atVariable,Coding.hard,h.var_mark v hv]
  constructor
  · rintro ⟨z,hz,hz'⟩
    rcases (hl z).1 hz with ⟨v,hv,rfl⟩ | ⟨c,_,_,rfl⟩
    · exact ⟨v,hv.1,hv.2,Option.some.inj (hz'.symm.trans (hm v hv))⟩
    simp [mark,atClause] at hz'
  rintro ⟨v,hv,hd,rfl⟩
  exact ⟨_,(hl _).2 (Or.inl ⟨v,⟨hv,hd⟩,rfl⟩),hm v ⟨hv,hd⟩⟩

#print axioms records
end Locals
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end

/- Onward -/
/-! Check consistency using only a single local step, not a global
clock comparison. A variable at the outer radius still contributes its
incoming hard mark but generates no extra children. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 180000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput Schedule

def childrenOf (g : Coding) (n : ℕ) (f : Dict) (c : Cl) (u : Job) : Prop :=
  ∃ i, downPort c i ∧ u=(atVariable g n f (vtx c i)).1
def offshoots (g : Coding) (x : RootClauseScene) (n : ℕ) (f : Dict) (v : Vtx) (u : Job) : Prop :=
  ∃ s j, CanC x n (some (v,s,j)) ∧ u=(atClause g n f (some (v,s,j))).1
def buds (z : Row) := frontier z.1 z.2

structure Onward (g : Coding) (x : RootClauseScene) (n : ℕ) (f : Dict) : Prop
    extends Locals g x n f where
  root : ∀ u, u ∈ opening (2*n+2) (f []) ↔ childrenOf g n f none u
  cl : ∀ c, CanC x n c → c ≠ none → ∀ u,
      u ∈ buds (atClause g n f c) ↔ childrenOf g n f c u
  va : ∀ v, CanV x n v → ∀ u, u ∈ buds (atVariable g n f v) ↔ offshoots g x n f v u

namespace Onward
variable {g : Coding} {x : RootClauseScene} {n : ℕ} {f : Dict} (h : Onward g x n f)
include h

theorem closed : Closed (2*n+2) (f []) f (rows g x n f) := by
  have r0 : CanC x n none := ⟨trivial,Nat.zero_le _⟩
  intro z
  constructor
  · rintro (⟨v,hv,rfl⟩|⟨c,hc,hn,rfl⟩)
    · obtain ⟨c,i,hc,hi,rfl⟩ := from_parent hv
      refine ⟨rfl,?_⟩
      by_cases he : c = none
      · subst c; exact Or.inl ((h.root _).2 ⟨i,hi,rfl⟩)
      exact Or.inr ⟨_,Or.inr ⟨c,hc,he,rfl⟩,(h.cl c hc he _).2 ⟨i,hi,rfl⟩⟩
    rcases c with _|⟨v,s,j⟩
    · contradiction
    have hv : CanV x n v := down_vertex 0 hc
    exact ⟨rfl,Or.inr ⟨_,Or.inl ⟨v,hv,rfl⟩,(h.va _ hv _).2 ⟨s,j,hc,rfl⟩⟩⟩
  rintro ⟨hz,hz'⟩
  have matchV {v : Vtx} (hv : CanV x n v) (he : z.1=(atVariable g n f v).1) :
      z ∈ rows g x n f := by
    refine Or.inl ⟨v,hv,Prod.ext he ?_⟩
    rw [hz,he]
    rfl
  rcases hz' with hr|⟨w,hw,hb⟩
  · obtain ⟨i,_,hi⟩ := (h.root z.1).1 hr
    exact matchV (down_vertex i r0) hi
  rcases hw with ⟨v,hv,rfl⟩|⟨c,hc,hn,rfl⟩
  · obtain ⟨s,j,hc,he⟩ := (h.va _ hv _).1 hb
    refine Or.inr ⟨_,hc,by simp,Prod.ext he ?_⟩
    rw [hz,he]
    rfl
  obtain ⟨i,_,hi⟩ := (h.cl c hc hn _).1 hb
  exact matchV (down_vertex i hc) hi

theorem encode_records (l : PlainWindow 0) (ht : terminal (2*n+2) none (f []::l)) :
    let t := labelled frontier (opening (2*n+2) (f [])) l
    (∀ z ∈ t, z.2 = f z.1.1) → g.Records x n t := by
  intro t hh
  have he : {z | z ∈ t} = rows g x n f :=
    closed_unique _ _ _ (closed_actual _ _ _ _ ht hh) h.closed
  exact h.toLocals.records t (fun z => Set.ext_iff.mp he z)

end Onward

theorem actual_fit {g : Coding} {x : RootClauseScene} {caps : List ℕ} {f : Dict}
    (h : Onward g x caps.sum f) (l : PlainWindow 0)
    (ht : terminal (2*caps.sum+2) none (f []::l))
    (ha : ∀ z ∈ labelled frontier (opening (2*caps.sum+2) (f [])) l, z.2=f z.1.1) :
    PhysicalFit caps x (f []::l) :=
  g.records_fit x caps _ (h.encode_records l ht ha) (prefix_closed _ _ _ ht)

#print axioms actual_fit
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end

/- Splice -/
/-! The true window check as an explicit local slot specification.
The incoming letter on a child must be the parent's symbol, and each
downward socket is used exactly once. The radius is *not* a premise. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput Schedule

def arrival (p : Word) := p.1.2 p.2

def free (p : Word) (isRoot : Bool) (k : ℕ) (y : X 0) : Prop :=
  ∃ i : Fin p.1.1, (isRoot=true ∨ i ≠ p.2) ∧ k=i.val ∧ y=p.1.2 i

theorem children_mem (a : Address) (b : Bool) (d : ℕ) (p : Word) (r : Bool) (u : Job) :
    u ∈ (off b d p r).map (nameSlot a) ↔
      ∃ k y, free p r k y ∧ u=(k::a,b,y,d) := by
  simp only [off,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨z,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨_,_,⟨i,hi,rfl,rfl⟩,rfl⟩
  rintro ⟨k,y,⟨i,hi,rfl,rfl⟩,rfl⟩
  exact ⟨_,⟨i,hi,rfl⟩,rfl⟩

structure Splice (g : Coding) (x : RootClauseScene) (f : Dict) : Prop where
  local_reads : ∀ n, Locals g x n f
  digits : ∀ c, rootClauseExists x.1 c → ∀ k y,
    free (f (g.cc c)) (decide (c=none)) k y ↔
      ∃ i, downPort c i ∧ k=(g.slots c i).val ∧ y=arrival (f (g.vv (vtx c i)))
  arms : ∀ v, rootVariableExists x.1 v → ∀ k y,
    free (f (g.vv v)) false k y ↔
      ∃ s j, j < rootChildCount x.1 v s ∧ k=g.sockets v (s,j) ∧
        y=arrival (f (g.cc (some (v,s,j))))

theorem down_length (c : Cl) (i : Fin 3) (hi : downPort c i) :
    (vtx c i).2.length = generation c := by
  rcases c with _|⟨v,s,k⟩
  · rfl
  simp [vtx,generation,namedRootPort,hi.resolve_left (by simp)]

namespace Splice
variable {g : Coding} {x : RootClauseScene} {f : Dict}
    (h : Splice g x f)
include h

theorem cl_children (n : ℕ) (c : Cl) (hc : rootClauseExists x.1 c) (u : Job) :
    u ∈ (off false (2*(n+1-generation c)) (f (g.cc c)) (decide (c=none))).map
      (nameSlot (g.cc c)) ↔ childrenOf g n f c u := by
  rw [children_mem]
  have hp (i) (hi : downPort c i) :
      (atVariable g n f (vtx c i)).1 =
        ((g.slots c i).val::g.cc c,false,arrival (f (g.vv (vtx c i))),2*(n+1-generation c)) := by
    simp only [atVariable,arrival,down_length c i hi,down_address g hi]
  constructor
  · rintro ⟨k,y,hk,rfl⟩
    obtain ⟨i,hi,rfl,rfl⟩ := (h.digits c hc _ _).1 hk
    exact ⟨i,hi,(hp i hi).symm⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,_,(h.digits c hc _ _).2 ⟨i,hi,rfl,rfl⟩,hp i hi⟩

theorem va_children (n : ℕ) (v : Vtx) (hv : CanV x n v) (u : Job) :
    u ∈ buds (atVariable g n f v) ↔ offshoots g x n f v u := by
  change u ∈ (if 2*(n+1-v.2.length)=0 then [] else
      (off true (2*(n+1-v.2.length)-1) (f (g.vv v)) false).map (nameSlot (g.vv v))) ↔ _
  split
  · constructor
    · intro he;contradiction
    rintro ⟨s,j,⟨_,hd⟩,_⟩
    change v.2.length+1≤n+1 at hd
    omega
  rw [children_mem]
  have hp (s j) : (atClause g n f (some (v,s,j))).1 =
      (g.sockets v (s,j)::g.vv v,true,arrival (f (g.cc (some (v,s,j)))),
        2*(n+1-v.2.length)-1) := by
    simp only [atClause,arrival,generation,Coding.cc]
    rw [show 2*(n+1-(v.2.length+1))+1 = 2*(n+1-v.2.length)-1 by omega]
  constructor
  · rintro ⟨k,y,hk,rfl⟩
    obtain ⟨s,j,hj,rfl,rfl⟩ := (h.arms v hv.1 _ _).1 hk
    exact ⟨s,j,⟨⟨hv.1,hj⟩,show v.2.length+1≤n+1 by omega⟩,(hp s j).symm⟩
  rintro ⟨s,j,hc,rfl⟩
  exact ⟨_,_,(h.arms v hv.1 _ _).2 ⟨s,j,hc.1.2,rfl,rfl⟩,hp s j⟩

theorem onward (n : ℕ) : Onward g x n f := by
  refine ⟨h.local_reads n,?_,?_,h.va_children n⟩
  · intro u
    have he := h.cl_children n none trivial u
    simpa [generation,Coding.cc,opening,Nat.mul_add] using he
  intro c hc hn u
  have he := h.cl_children n c hc.1 u
  simp only [decide_eq_false hn] at he
  simpa only [buds,atClause,frontier,Nat.succ_ne_zero,ite_false,Bool.not_true,Nat.add_sub_cancel] using he

#print axioms onward
end Splice
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end
