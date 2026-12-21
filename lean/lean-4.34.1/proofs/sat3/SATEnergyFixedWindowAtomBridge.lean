module

public import SATEnergyFixedWindowAtoms
public import SATEnergyFixedWindowFitClock
@[expose] public section

/- Witness -/
/-! Only the positive atoms of a putative physical coupling need
witnesses. A lower bound on each of those atoms suffices: any surplus
is already paid for by a deficit on its complement. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 220000
namespace Response.SATModel.EnergyBridge.StreamTest
open WindowTrace
attribute [local instance] listSpace listSingle

theorem positive_lower {Ω : Type} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (P : ℕ → Measure Ω) [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)]
    (h : ∀ x, 0 < μ.real {x} → ∃ a : ℝ, μ.real {x} ≤ a ∧
       Tendsto (fun n => (P n).real {x}) atTop (𝓝 a)) (x : Ω) :
    Tendsto (fun n => (P n).real {x}) atTop (𝓝 (μ.real {x})) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨F,hF,hc⟩ := CensusReturn.exists_positive_window_witness μ (half_pos he)
  have hd (E : Set Ω) : ∀ᶠ n in atTop, μ.real E - (P n).real E < ε := by
    let H := F.filter (fun y => y ∈ E)
    have hsub : (↑H : Set Ω) ⊆ E := fun _ hy => (Finset.mem_filter.mp hy).2
    have hs : E ⊆ (↑H : Set Ω) ∪ (↑F : Set Ω)ᶜ := by
      intro y hy
      by_cases t : y ∈ F
      · exact Or.inl (Finset.mem_filter.mpr ⟨t,hy⟩)
      exact Or.inr t
    have hh (y : Ω) (hy : y ∈ H) := h y (hF y (Finset.mem_filter.mp hy).1)
    choose! a ha ht using hh
    have h₁ : μ.real (↑H : Set Ω) ≤ ∑ y ∈ H, a y := by
      rw [← sum_measureReal_singleton H]
      exact Finset.sum_le_sum ha
    have h₂ : Tendsto (fun n => (P n).real (↑H : Set Ω)) atTop (𝓝 (∑ y ∈ H, a y)) := by
      simp_rw [← sum_measureReal_singleton H]
      exact tendsto_finsetSum _ ht
    filter_upwards [h₂.eventually (lt_mem_nhds
      (show μ.real (↑H : Set Ω)-ε/2 < ∑ y ∈ H, a y by linarith))] with n hn
    have h₃ := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
    have h₄ := (measureReal_mono (μ := P n) hsub)
    linarith
  filter_upwards [hd {x},hd {x}ᶜ] with n hn hn'
  rw [measureReal_compl (measurableSet_singleton _),
    measureReal_compl (measurableSet_singleton _)] at hn'
  have hu : μ.real Set.univ = 1 := by simp [Measure.real]
  have hv : (P n).real Set.univ = 1 := by simp [Measure.real]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

def Witness (r : ℕ) (μ : Measure (PlainWindow 0)) (l : PlainWindow 0) : Prop :=
  ∃ p t, l=p::t ∧ p.1.1=3 ∧ terminal r none (p::t) ∧
    ∃ T : Fin 3 → Cyl, Compiled r p t T ∧ ∀ G : Fin 3 → UnitProbe,
      (∀ i, Law (T i) false (G i)) →
        μ.real {l} ≤ ∫ w, payment (gate p) G w ∂actualClauseSignedWordBase

theorem limit_of_witness (r : ℕ) (μ : Measure (PlainWindow 0)) [IsProbabilityMeasure μ]
    (h : ∀ x, 0 < μ.real {x} → Witness r μ x) :
    ∀ x, Tendsto (fun d => (projected r d).real {x}) atTop (𝓝 (μ.real {x})) := by
  refine positive_lower μ (projected r) ?_
  intro x hx
  obtain ⟨p,t,rfl,hp,_,T,hT,hf⟩ := h x hx
  choose G hG using fun i => exists_law (T i) false
  exact ⟨_,hf G hG,limit_atom _ _ _ hp T hT G hG⟩

def SceneWitness : Prop :=
  ∀ caps : List ℕ, ∃ ν : Measure (RootClauseScene × PlainWindow 0), IsProbabilityMeasure ν ∧
    MeasurePreserving Prod.fst ν rootedClauseWarningLaw ∧
    (∀ᵐ w ∂ν, PhysicalFit caps w.1 w.2) ∧
    ∀ x, 0 < (ν.map Prod.snd).real {x} → Witness (2*caps.sum+2) (ν.map Prod.snd) x

theorem realization_of_witness (h : SceneWitness) (p : Redraw.PriceOffer newDraw) :
    Boundary.Realization 0 := by
  apply realization_of_coupled _ p
  intro caps
  obtain ⟨ν,hν,hfst,hfit,ha⟩ := h caps
  let _ : IsProbabilityMeasure (ν.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hν
  exact ⟨ν,hν,hfst,hfit,limit_of_witness _ _ ha⟩
#print axioms realization_of_witness
end Response.SATModel.EnergyBridge.StreamTest
end

/- Sketch -/
/-! Emit exact, *unlabelled* geometry. No numerical visit id, finite
bank or tests occur in Sketch: every injective relabelling is harmless.
The only two incident data are signed slot matches and hard marks. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 240000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open CensusReturn Schedule RepairClockInput

abbrev Trace := List (LogEntry (X 0))
abbrev Edge := (Address × Fin 3) × Address × Bool
abbrev Mark := Address × Option Bool

def addresses (l : Trace) := [] :: l.map (fun z => z.1.1)
def edge (z : LogEntry (X 0)) : Edge :=
  let a := z.1.1
  if z.1.2.1 then ((a,port3 z.2.2.val),(a.tail,z.1.2.2.1.1))
  else ((a.tail,port3 (a.headD 0)),(a,(z.2.1.2 z.2.2).1))
def mark (z : LogEntry (X 0)) : Option Mark :=
  if z.1.2.1 then none else some (z.1.1,hardMarkFromWordHits (visibleHit 0) z.2.1)

def labelEdge (N : Address → ℕ) (e : Edge) : NamedLiteral :=
  ((N e.1.1,e.1.2),(N e.2.1,e.2.2))

theorem label_edge (N : Address → ℕ) (z : LogEntry (X 0)) :
    labelEdge N (edge z) = emit N z := by
  simp only [edge,emit]
  split <;> rfl

theorem label_mark (N : Address → ℕ) (z : LogEntry (X 0)) :
    (mark z).map (Prod.map N id) = hardEntry N (visibleHit 0) z := by
  simp only [mark,hardEntry]
  split <;> rfl

def code {D : Type} (l : Trace) (N : Address → ℕ) {L : ℕ} (h : Valid L l N) (e : D ↪ Address)
    (he : ∀ d, e d ∈ addresses l) : D ↪ ℕ :=
  ⟨fun d => N (e d),fun a b hab => e.injective (List.inj_on_of_nodup_map h.2.1 (he a) (he b) hab)⟩

section
variable {V C : Type} (W : RepairClockInput V C) (c : C) (l : Trace)

def portEdge (vars : V ↪ Address) (clauses : C ↪ Address) (slots : C → Equiv.Perm (Fin 3))
    (frame : V → Bool) (i : C) (j : Fin 3) : Edge :=
  ((clauses i,slots i j),(vars (W.port i j).1,frameGauge (frame (W.port i j).1) (W.port i j).2))

structure Sketch where
  frame : V → Bool
  vars : V ↪ Address
  clauses : C ↪ Address
  slots : C → Equiv.Perm (Fin 3)
  usedV : ∀ v, vars v ∈ addresses l
  usedC : ∀ i, clauses i ∈ addresses l
  edge_iff : ∀ e, e ∈ l.map edge ↔ ∃ i j, e = portEdge W vars clauses slots frame i j
  hard_iff : ∀ m, m ∈ l.filterMap mark ↔ ∃ v, m = (vars v,(W.hard v).map (frameGauge (frame v)))
  root : clauses c=[]

namespace Sketch
variable {W c l} (s : Sketch W c l) {L : ℕ} {N : Address → ℕ} (h : Valid L l N)
abbrev Vn := code l N h s.vars s.usedV
abbrev Cn := code l N h s.clauses s.usedC

theorem edges (e : NamedLiteral) :
    e ∈ edgePacket N l ↔ ∃ i j, e =
    ((s.Cn h i,s.slots i j),(s.Vn h (W.port i j).1,
      frameGauge (s.frame (W.port i j).1) (W.port i j).2)) := by
  rw [edgePacket,List.mem_toFinset]
  have he : l.map (emit N) = (l.map edge).map (labelEdge N) := by
    rw [List.map_map];exact List.map_congr_left (fun z _ => (label_edge N z).symm)
  rw [he,List.mem_map]
  constructor
  · rintro ⟨e',he',rfl⟩
    obtain ⟨i,j,rfl⟩ := (s.edge_iff e').1 he'
    exact ⟨i,j,rfl⟩
  rintro ⟨i,j,rfl⟩
  exact ⟨_,(s.edge_iff _).2 ⟨i,j,rfl⟩,rfl⟩

theorem marks (m : ℕ × Option Bool) :
    m ∈ markPacket N (visibleHit 0) l ↔
      ∃ v, m = (s.Vn h v,(W.hard v).map (frameGauge (s.frame v))) := by
  rw [markPacket,List.mem_toFinset]
  have he : l.filterMap (hardEntry N (visibleHit 0)) =
      (l.filterMap mark).map (Prod.map N id) := by
    rw [List.map_filterMap]
    exact congrArg (fun f => l.filterMap f) (funext fun z => (label_mark N z).symm)
  rw [he,List.mem_map]
  constructor
  · rintro ⟨m',hm,rfl⟩
    obtain ⟨v,rfl⟩ := (s.hard_iff m').1 hm
    exact ⟨v,rfl⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,(s.hard_iff _).2 ⟨v,rfl⟩,rfl⟩

def toMatch (s : Sketch W c l) (h : Valid L l N) (active : ∀ i, W.active i) :
    Match W (edgePacket N l) (markPacket N (visibleHit 0) l) c L where
  frame := s.frame
  vars := s.Vn h
  clauses := s.Cn h
  slots := s.slots
  ports := by
    intro i j
    have he : ∃ z, ((s.Cn h i,s.slots i j),z) ∈ edgePacket N l :=
      ⟨_,(s.edges h _).2 ⟨i,j,rfl⟩⟩
    simp only [targetClock,packetClock,dite_eq_left he]
    obtain ⟨k,t,hkt⟩ := (s.edges h _).1 (Classical.choose_spec he)
    have hi := congrArg (fun e => e.1.1) hkt
    have hj := congrArg (fun e => e.1.2) hkt
    have heq := congrArg Prod.snd hkt
    obtain rfl := (s.Cn h).injective hi
    obtain rfl := (s.slots i).injective hj
    exact heq
  active := by
    intro i
    refine iff_of_true ?_ (active i)
    intro j
    obtain ⟨k,rfl⟩ := (s.slots i).surjective j
    exact ⟨_,(s.edges h _).2 ⟨i,k,rfl⟩⟩
  covers := by
    intro i hi
    obtain ⟨z,hz⟩ := hi 0
    obtain ⟨k,t,hkt⟩ := (s.edges h _).1 hz
    exact ⟨k,(congrArg (fun e => e.1.1) hkt).symm⟩
  hard := by
    intro v
    have hm : ∃ z, (s.Vn h v,z) ∈ markPacket N (visibleHit 0) l :=
      ⟨_,(s.marks h _).2 ⟨v,rfl⟩⟩
    rw [getHard,dite_eq_left hm]
    obtain ⟨u,hu⟩ := (s.marks h _).1 (Classical.choose_spec hm)
    obtain rfl := (s.Vn h).injective (congrArg Prod.fst hu)
    exact congrArg Prod.snd hu
  small := fun v => Nat.lt_succ_of_le (h.2.2 _ (List.mem_map.mpr ⟨_,s.usedV v,rfl⟩))
  root := by change N (s.clauses c) = 0;rw [s.root,h.1]
end Sketch
end
#print axioms Sketch.toMatch
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end
