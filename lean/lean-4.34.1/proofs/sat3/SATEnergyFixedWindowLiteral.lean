module

public import SATEnergyFixedWindowPaths
@[expose] public section

/- Ordinal -/
/-! Visit ordinals assigned to jobs. Both the decoded queue and the
signed logged list specify the same bipartite packet, including hard
marks. Repeated references to an owner do not add records. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 175000
open scoped Classical ENNReal
open Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule

def Consecutive (N : Address → ℕ) (k : ℕ) (l : List Address) : Prop :=
  l.map N = List.range' k l.length

theorem ordinals (l : List Address) (h : l.Nodup) (k : ℕ) :
    ∃ N, Consecutive N k l := by
  induction l generalizing k with
  | nil => exact ⟨fun _ => 0,rfl⟩
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
    obtain ⟨N,hN⟩ := ih ht (k+1)
    let M := fun p => if p = a then k else N p
    have hm : l.map M = l.map N := List.map_congr_left (fun p hp =>
      ite_eq_right (show p ≠ a from fun e => ha (e ▸ hp)))
    refine ⟨M,?_⟩
    unfold Consecutive at *
    rw [List.map_cons,List.length_cons,List.range'_succ,hm,hN]
    simp [M]

theorem Consecutive.head_tail {N : Address → ℕ} {k : ℕ} {l : List Address} {a : Address}
    (h : Consecutive N k (a::l)) : N a = k ∧ Consecutive N (k+1) l := by
  unfold Consecutive at *
  rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at h
  exact h

section
variable {X : Type} {u : ℕ}
abbrev ReadStep (X : Type) (u : ℕ) := Inquiry X u × SideMark X u

def ordinalJob (N : Address → ℕ) (t : Inquiry X u) := (N t.1.tail, t.2)
def ordinalEdge (N : Address → ℕ) (p : ReadStep X u) : NamedMarkEdge X u :=
  ((N p.1.1.tail,p.1.2.1),(N p.1.1,p.2))

variable {p : ℕ} (v : Inventory p u)
  {K : Inquiry X u → SideMark X u → ℝ≥0∞}
  {C : Inquiry X u → SideMark X u → List (Inquiry X u)}
  (hc : ∀ t m, (C t m).map Prod.snd = nominalChildren v m t.2.2)
  (ha : ∀ t m, ∀ b ∈ C t m, b.1.tail = t.1)

include hc ha in
theorem decode_edges {q : List (Inquiry X u)} {l : List (ReadStep X u)}
    (h : Live K C q l) (N : Address → ℕ) (k : ℕ)
    (hn : Consecutive N k (l.map (fun w => w.1.1)))
    (suffix : List (NominalEvent X u)) :
    decodeNamedEdges v (q.map (ordinalJob N)) k ((l.map (fun w => NominalEvent.got w.2)) ++ suffix) =
      l.map (ordinalEdge N) := by
  induction h generalizing k with
  | nil => simp [decodeNamedEdges]
  | @cons t m q l _ _ ih =>
    obtain ⟨hh,ht⟩ := hn.head_tail
    have he : (C t m).map (ordinalJob N) = (nominalChildren v m t.2.2).map (fun z => (k,z)) := by
      rw [← hc,List.map_map]
      apply List.map_congr_left
      intro b hb
      simp only [ordinalJob,ha t m b hb,hh,Function.comp_apply]
    simp only [List.map_cons,List.cons_append,ordinalJob,decodeNamedEdges]
    have hi := ih (k+1) ht
    rw [List.map_append,he] at hi
    rw [hi]
    simp only [ordinalEdge,hh]

end

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)

omit [Fintype Y] in
theorem decode_actual (x : s.X) (i : Fin s.u) (d : ℕ) {l : s.Trace}
    (h : Live (fresh s.G) s.jobs (s.rootTasks x i d) l)
    (N : Address → ℕ) (hn : Consecutive N 0 ([] :: l.map (fun p => p.1.1)))
    {L : ℕ} (hl : l.length ≤ L) :
    rootNamedPacket s.names x i d (decodeEvents L (padded L (l.map (fun p => NominalEvent.got p.2)))) =
      l.map (ordinalEdge N) := by
  obtain ⟨hz,ht⟩ := hn.head_tail
  have ha : ∀ t m, ∀ b ∈ s.jobs t m, b.1.tail = t.1 := by
    intro t m b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rfl
  have hr : (s.rootTasks x i d).map (ordinalJob N) =
      (nominalClauseRoot x i d).map (fun z => (0,z)) := by
    simp [rootTasks,ordinalJob,askChild,hz,Function.comp_def]
  unfold padded rootNamedPacket
  rw [decodeEvents_encode _ _ (by simp only [List.length_map,List.length_append,List.length_replicate]; omega),←hr]
  exact decode_edges s.names s.job_children ha h N 1 ht _

#print axioms decode_actual
end Frame
end Response.SATModel.EnergyBridge.WindowTrace
end

/- Literal -/
/-! Each labelled record determines one literal. Incoming variable
records, and only these, suffice for the hard field: an outgoing occurrence
contains exactly the mark already assigned when the owner was born. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 180000
open scoped Classical ENNReal
open Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule

def port3 (n : ℕ) : Fin 3 := ⟨n%3,by omega⟩

@[simp] theorem port3_fin (i : Fin 3) : port3 i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

variable {Y : Type} (N : Address → ℕ) (hit : Y → Bool)

def emit (z : LogEntry (Bool × Y)) : NamedLiteral :=
  let a := z.1.1
  if z.1.2.1 then ((N a,port3 z.2.2.val),(N a.tail,z.1.2.2.1.1))
  else ((N a.tail,port3 (a.headD 0)),(N a,(z.2.1.2 z.2.2).1))

def hardEntry (z : LogEntry (Bool × Y)) : Option (ℕ × Option Bool) :=
  if z.1.2.1 then none else some (N z.1.1,hardMarkFromWordHits hit z.2.1)

def edgePacket (l : List (LogEntry (Bool × Y))) : Finset NamedLiteral :=
  (l.map (emit N)).toFinset

def markPacket (l : List (LogEntry (Bool × Y))) : Finset (ℕ × Option Bool) :=
  (l.filterMap (hardEntry N hit)).toFinset

namespace Frame
variable [Fintype Y] (s : Frame Y) (x : s.X) (i : Fin s.u) (d : ℕ) {l : s.Trace}
  (h : Live (fresh s.G) s.jobs (s.rootTasks x i d) l)

include h in
omit [Fintype Y] in
theorem enter_cases {t : Inquiry s.X s.u} {m : SideMark s.X s.u} (ht : (t,m) ∈ l) :
    t ∈ s.rootTasks x i d ∨ ∃ p ∈ l, t ∈ s.jobs p.1 p.2 := by
  have he : t ∈ l.map Prod.fst := List.mem_map.mpr ⟨(t,m),ht,rfl⟩
  rw [h.ledger,List.mem_append,List.mem_flatMap] at he
  exact he

include h in
omit [Fintype Y] in
theorem enter_head {t : Inquiry s.X s.u} {m : SideMark s.X s.u} (ht : (t,m) ∈ l) :
    t.1.headD 0 = (s.symbol t.2.1).2.val := by
  rcases s.enter_cases x i d h ht with he | ⟨p,_,he⟩
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    rfl
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    rfl

omit [Fintype Y] in
theorem emit_one (t : Inquiry s.X s.u) (m : SideMark s.X s.u)
    (hh : t.1.headD 0 = (s.symbol t.2.1).2.val) (hs : m.1 = !t.2.1.1) :
    namedLiteralOf s.names (ordinalEdge N (t,m)) = some (emit N (s.annotate (t,m))) := by
  obtain ⟨a,⟨b,w,k⟩,j⟩ := t
  obtain ⟨e,z,q⟩ := m
  change e = !b at hs
  subst e
  cases b
  · change a.headD 0 = (finProdFinEquiv.symm k).2.val at hh
    change some ((N a.tail,(finProdFinEquiv.symm k).2),(N a,(s.names (finProdFinEquiv.symm q)).2)) =
      some ((N a.tail,port3 (a.headD 0)),(N a,((s.symbol (true,z,q)).1.2 (s.symbol (true,z,q)).2).1))
    rw [hh,port3_fin,s.read_sign z q]
  · change some ((N a,(finProdFinEquiv.symm q).2),(N a.tail,(s.names (finProdFinEquiv.symm k)).2)) =
      some ((N a,port3 (finProdFinEquiv.symm q).2.val),
        (N a.tail,((s.symbol (true,w,k)).1.2 (s.symbol (true,w,k)).2).1))
    rw [port3_fin,s.read_sign w k]

include h in
omit [Fintype Y] in
theorem emit_all :
    namedLiteralPacket s.names (l.map (ordinalEdge N)) = edgePacket N (l.map s.annotate) := by
  unfold namedLiteralPacket edgePacket
  have he (r : ReadStep s.X s.u) (hr : r ∈ l) :
      namedLiteralOf s.names (ordinalEdge N r) = some (emit N (s.annotate r)) :=
    s.emit_one N r.1 r.2 (s.enter_head x i d h hr) (fresh_flip s.G _ _ (h.positive r hr))
  ext b
  simp only [List.mem_toFinset,List.mem_filterMap,List.mem_map]
  constructor
  · rintro ⟨q,⟨r,hr,rfl⟩,hq⟩
    rw [he r hr] at hq
    exact ⟨_,⟨r,hr,rfl⟩,Option.some.inj hq⟩
  · rintro ⟨q,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨_,⟨r,hr,rfl⟩,he r hr⟩

omit [Fintype Y] in
theorem mark_one (r : ReadStep s.X s.u) (hs : r.2.1 = !r.1.2.1.1) :
    namedHardOf s.names (s.hard hit) (ordinalEdge N r).2 = hardEntry N hit (s.annotate r) := by
  obtain ⟨⟨a,⟨b,w,k⟩,j⟩,e,z,q⟩ := r
  change e = !b at hs
  subst e
  cases b
  · exact congrArg (fun v => some (N a,v)) (s.read_hard hit z q)
  · rfl

omit [Fintype Y] in
theorem mark_owner (p : ReadStep s.X s.u) (t : Inquiry s.X s.u) (ht : t ∈ s.jobs p.1 p.2) :
    namedHardOf s.names (s.hard hit) (N t.1.tail,t.2.1) =
      namedHardOf s.names (s.hard hit) (ordinalEdge N p).2 := by
  obtain ⟨⟨a,b,k⟩,c,z,j⟩ := p
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  change r ∈ nominalChildren s.names (c,z,j) k at hr
  change namedHardOf s.names (s.hard hit) (N a,r.1) =
    namedHardOf s.names (s.hard hit) (N a,c,z,j)
  unfold nominalChildren at hr
  split at hr
  · simp at hr
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
  have hx := (List.mem_filter.mp hm).1
  cases c
  · obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hx
    rfl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have e := of_decide_eq_true (List.mem_filter.mp hi).2
    simp only [namedHardOf,e]

include h in
omit [Fintype Y] in
theorem mark_all :
    packetHardRecords s.names (s.hard hit) (l.map (ordinalEdge N)) = markPacket N hit (l.map s.annotate) := by
  have he (r : ReadStep s.X s.u) (hr : r ∈ l) :
      namedHardOf s.names (s.hard hit) (ordinalEdge N r).2 = hardEntry N hit (s.annotate r) :=
    s.mark_one N hit r (fresh_flip s.G _ _ (h.positive r hr))
  ext b
  simp only [packetHardRecords,markPacket,List.mem_toFinset,List.mem_filterMap,List.mem_flatMap,
    List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨q,⟨_,⟨r,hr,rfl⟩,hq⟩,hb⟩
    rcases hq with rfl | rfl
    · rcases s.enter_cases x i d h hr with hx | ⟨p,hp,hx⟩
      · obtain ⟨t,m⟩ := r
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hz
        contradiction
      · rw [show (ordinalEdge N r).1 = (N r.1.1.tail,r.1.2.1) by rfl,s.mark_owner N hit p r.1 hx,
          he p hp] at hb
        exact ⟨_,⟨p,hp,rfl⟩,hb⟩
    · rw [he r hr] at hb
      exact ⟨_,⟨r,hr,rfl⟩,hb⟩
  · rintro ⟨_,⟨r,hr,rfl⟩,hb⟩
    exact ⟨_,⟨_,⟨r,hr,rfl⟩,Or.inr rfl⟩,(he r hr).trans hb⟩

#print axioms emit_all
#print axioms mark_all
end Frame
end Response.SATModel.EnergyBridge.WindowTrace
end
