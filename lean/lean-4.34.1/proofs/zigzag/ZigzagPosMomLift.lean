module

public import ZigzagPosMomClipLower
public import ZigzagPosMomDamage
public import ZigzagShadowProject
@[expose] public section

/-! Lifting a marked term to a larger ambient graph. Every edge
outside the chosen vertices has field zero, so the same absence
bound applies to arbitrary sets of ambient edges. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Shadow
variable {n x b : ℕ} {V : Block n}

def liftField (h : V.card = x) (θ : EdgeField x) (e : Fin n × Fin n) :=
  if g : ∃ f, edge h f = e then θ g.choose else 0

theorem liftField_edge (h : V.card = x) (θ : EdgeField x) (f : Fin x × Fin x) :
    liftField h θ (edge h f) = θ f := by
  unfold liftField
  split
  · rename_i a
    exact congrArg θ ((edge h).injective a.choose_spec)
  rename_i g
  exact (g ⟨f,rfl⟩).elim

theorem liftField_bound (h : V.card = x) (θ : EdgeField x) {Θ : ℝ} (nn : 0 ≤ Θ)
    (cap : ∀ e ∈ ER.pairs x, |θ e| ≤ Θ) :
    ∀ e ∈ ER.pairs n, |liftField h θ e| ≤ Θ := by
  intro e he
  by_cases g : ∃ f, edge h f = e
  · obtain ⟨f,rfl⟩ := g
    rw [liftField_edge]
    exact cap f ((edge_legal h f).mp he)
  simpa only [liftField,g,dite_false,abs_zero] using nn

theorem lift_sum (h : V.card = x) (θ : EdgeField x) (G : Graph n) :
    ∑ e ∈ G.val, liftField h θ e = ∑ e ∈ (project h G).val, θ e := by
  have s : (project h G).val.map (edge h) ⊆ G.val := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact (mem_project h G f).mp hf
  rw [← sum_subset s (f:=liftField h θ) (by
    intro e he hn
    unfold liftField
    split
    · rename_i g
      obtain ⟨f,rfl⟩ := g
      exact (hn (mem_map.mpr ⟨f,(mem_project h G f).mpr he,rfl⟩)).elim
    exact rfl),sum_map]
  exact sum_congr rfl (fun f _ => liftField_edge h θ f)

theorem lift_miss (h : V.card = x) (R : ER.Edges x) (G : Graph n) :
    Zigzag.miss (R.map (edge h)) G = Zigzag.miss R (project h G) := by
  have iff : Disjoint G.val (R.map (edge h)) ↔ Disjoint (project h G).val R := by
    constructor
    · intro d
      exact disjoint_left.mpr fun f hf hr => disjoint_left.mp d ((mem_project h G f).mp hf)
        (mem_map.mpr ⟨f,hr,rfl⟩)
    intro d
    refine disjoint_left.mpr ?_
    intro e he hr
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hr
    exact disjoint_left.mp d ((mem_project h G f).mpr he) hf
  simp only [Zigzag.miss,iff]

def liftMark (h : V.card = x) (m : Mark x b) : MarkedTerm n (Label x b) :=
  ⟨m.forced.map (edge h),liftField h m.field,m.tag,m.center⟩

def liftSets (h : V.card = x) (U : Label x b) := (sets U).map (edge h)

theorem lift_weight (h : V.card = x) (m : Mark x b) (G : Graph n) :
    (liftMark h m).weight (liftSets h) G = m.weight sets (project h G) := by
  simp only [liftMark,MarkedTerm.weight,fieldTerm,lift_sum,lift_miss,tagPenalty,liftSets]

#print axioms lift_weight
end CountGate

end Response.Zigzag.Replica.FibreRepair
