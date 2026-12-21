module

public import SATEnergyFixedWindowTrace
public import SATEnergyWordPortContinuation
@[expose] public section

/-! A single clause-rooted ordered read. Before the first draw there is
no queue. A root records its full word (its distinguished index is ignored);
continuations record the entering index, and only that occurrence is
excluded from the next generation. Empty queues use deterministic padding.
All limits below are at fixed depth and fixed transcript length. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Set

namespace Response.SATModel.EnergyBridge.WindowTrace
attribute [local instance] listSpace listSingle

variable {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

abbrev Queue (X : Type) := Option (List (Bool × X × ℕ))

def children (s : Bool) (d : ℕ) (p : AtWordPort X) (root : Bool) :
    List (Bool × X × ℕ) :=
  ((List.finRange p.1.1).filter fun i => root || decide (i ≠ p.2)).map
    (fun i => (s,p.1.2 i,d))

def expand (d : ℕ) : Queue X → AtWordPort X → Queue X
  | none, p => some (children false d p true)
  | some [], _ => some []
  | some ((_,_,0)::tail), _ => some tail
  | some ((s,_,j+1)::tail), p => some (tail ++ children (!s) j p false)

def reading (pad : X) (ρ : Measure (AtWordPort X)) (K : Bool → X → Measure (AtWordPort X)) :
    Queue X → Measure (AtWordPort X)
  | none => ρ
  | some [] => Measure.dirac (defaultWordPort pad)
  | some ((s,a,_)::_) => K s a

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem reading_prob (pad : X) (ρ : Measure (AtWordPort X))
    (K : Bool → X → Measure (AtWordPort X))
    (hρ : IsProbabilityMeasure ρ) (hK : ∀ s a, IsProbabilityMeasure (K s a))
    (q : Queue X) : IsProbabilityMeasure (reading pad ρ K q) := by
  match q with
  | none => exact hρ
  | some [] => rw [reading]; infer_instance
  | some ((s,a,_)::_) => exact hK s a

variable (ν : Bool → Measure (CountedReport X))

def reachable : Queue X → Prop
  | none => True
  | some l => ∀ z ∈ l, wordSocketLaw (ν z.1) {z.2.1} ≠ 0

theorem children_live (balance : ∀ s t, wordSocketLaw (ν s) = wordSocketLaw (ν t))
    (s t : Bool) (j : ℕ) (p : AtWordPort X) (root : Bool) (hw : ν t {p.1} ≠ 0) :
    reachable ν (some (children s j p root)) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  change wordSocketLaw (ν s) {p.1.2 i} ≠ 0
  rw [balance s t,← atWordPort_fiber]
  have hm : ({⟨p.1,i⟩} : Set (AtWordPort X)) ⊆ atPortLabel ⁻¹' {p.1.2 i} :=
    Set.singleton_subset_iff.mpr rfl
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono hm)
  rw [atWordPort_singleton]
  exact pos_iff_ne_zero.mpr hw

theorem step_live (balance : ∀ s t, wordSocketLaw (ν s) = wordSocketLaw (ν t))
    (pad : X) (ρ : Measure (AtWordPort X))
    (support : ∀ p, 0 < ρ.real {p} → ν true {p.1} ≠ 0) (d : ℕ)
    (q : Queue X) (hq : reachable ν q) (p : AtWordPort X)
    (hp : 0 < (reading pad ρ (fun s => markContinuation (ν s)) q).real {p}) :
    reachable ν (expand d q p) := by
  match q with
  | none => exact children_live ν balance false true d p true (support p hp)
  | some [] => exact hq
  | some ((_,_,0)::tail) =>
    intro z hz
    exact hq z (List.mem_cons_of_mem _ hz)
  | some ((s,a,j+1)::tail) =>
    have hcol : wordSocketLaw (ν s) {a} ≠ 0 := hq (s,a,j+1) List.mem_cons_self
    have hw : ν s {p.1} ≠ 0 := by
      intro h0
      change 0 < (markContinuation (ν s) a).real {p} at hp
      simp only [Measure.real,markContinuation_mass _ _ hcol,h0,ENNReal.zero_div,
        ite_self,ENNReal.toReal_zero,lt_self_iff_false] at hp
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hq z (List.mem_cons_of_mem _ hz)
    · exact children_live ν balance (!s) s j p false hw z hz

theorem queue_events (balance : ∀ s t, wordSocketLaw (ν s) = wordSocketLaw (ν t))
    (finite : ∀ s, IsFiniteMeasure (wordSocketLaw (ν s)))
    (pad : X) (ρ : Measure (AtWordPort X)) [IsProbabilityMeasure ρ]
    (support : ∀ p, 0 < ρ.real {p} → ν true {p.1} ≠ 0)
    (R : ℕ → Measure (AtWordPort X)) [∀ n, IsProbabilityMeasure (R n)]
    (K : ℕ → Bool → X → Measure (AtWordPort X))
    (hK : ∀ n s a, IsProbabilityMeasure (K n s a))
    (root : ∀ p, 0 < ρ.real {p} → Tendsto (fun n => (R n).real {p}) atTop (𝓝 (ρ.real {p})))
    (child : ∀ s a, wordSocketLaw (ν s) {a} ≠ 0 → ∀ p,
      0 < (markContinuation (ν s) a).real {p} →
      Tendsto (fun n => (K n s a).real {p}) atTop (𝓝 ((markContinuation (ν s) a).real {p})))
    (d k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set (List (AtWordPort X)),
      |(law (reading pad (R n) (K n)) (expand d) k none).real E -
       (law (reading pad ρ (fun s => markContinuation (ν s))) (expand d) k none).real E| < ε := by
  refine events _ (fun n => reading pad (R n) (K n)) _
    (reading_prob _ _ _ inferInstance (fun s a => ?_))
    (fun n => reading_prob _ _ _ inferInstance (hK n))
    (reachable ν) (step_live ν balance pad ρ support d) ?_ k none trivial he
  · let _ := finite s
    exact markContinuation_probability _ _
  · intro q hq p hp
    match q with
    | none => exact root p hp
    | some [] => exact tendsto_const_nhds
    | some ((s,a,j)::_) => exact child s a (hq (s,a,j) List.mem_cons_self) p hp

#print axioms step_live
#print axioms queue_events
end Response.SATModel.EnergyBridge.WindowTrace
