module

public import ZigzagRepairNextHighPrepared
@[expose] public section

/-! Restricted high_trials on residues deleting only the selected b-classes.
The room predicate enforces the same size bound as the damage estimate. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

variable {room : Block n → Prop}

structure HighRow (i : batch G b 0 q) (f : ℕ → ℕ) (w : ℝ) (a : Trial G b k room) : Prop where
  residue : a.V = left i.val.1 i.val.2
  weights : ∀ σ, a.w σ = patchWeight a.V (b-1)
    (theta (sites n b q) b f) (beta (sites n b q) b f)
  shape : Witness.Shape a.P (b-1) (slack b)
  profile : Witness.Profile a.P (b-1) true
  mass : topPoissonMean (sites n b q) (f (b-1)) (b-1)/2 + w ≤ log ((batch G b 0 q).card:ℝ) + log (Witness.expectedPartitions (b-1) a.P)
  hist : ∀ j ∈ Ico 1 b, multiplicity a.P j = f j

theorem high_trials (hd : Dimensions n b k q)
    (bound : ∀ T ∈ batch G b 0 q, room (left T.1 T.2))
    (hp : HighPrepared G b k q w) :
    ∃ f : ℕ → ℕ, Shape b (sites n b q) (colors k q) (saddle n b k q) f ∧
      roomy b (colors k q) ∧ ∃ a : batch G b 0 q → Trial G b k room,
      ∀ i, HighRow i f w (a i) := by
  obtain ⟨f,hf,hr,hh⟩ := hp
  refine ⟨f,hf,hr,?_⟩
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨P,hP,hi,hs,hg,he⟩ := hh i.val i.property
  obtain ⟨hT,hU,_⟩ := mem_menu (mem_batch.mp i.property).1
  have ht : Large.robust G b ⊆ seen G b := filter_subset _ _
  have hc : colors k q + i.val.1.card + i.val.2.card ≤ k := by
    have hw := hd.fit
    change colors k q + (counts i.val).1 + (counts i.val).2 ≤ k
    rw [(mem_batch.mp i.property).2]
    exact hw.le
  let x := sites n b q
  let V := left i.val.1 i.val.2
  let a : Trial G b k room :=
    ⟨i.val.1,i.val.2,hT.trans ht,hU,P,colors k q,hP,hc,bound i.val i.property,
      fun _ => patchWeight V (b-1) (theta x b f) (beta x b f),
      fun _ X => (sparseWeight_pos _ _ _ _ _ _ X).le,
      fun _ _ _ => sparseWeight_mono _ _ _ _ (theta_nn _ _ (by have := hd.big;omega) f)
        (beta_nn _ _ f)⟩
  exact ⟨a,rfl,fun _ => rfl,hs,hg,he,hi⟩

#print axioms high_trials

variable {i : batch G b 0 q} {r : Trial G b k room}

theorem HighRow.size (a : HighRow i f w r) : r.V.card = sites n b q := by
  rw [a.residue,sizes_of_batch i.property]

theorem HighRow.volume (a : HighRow i f w r) : Witness.points r.P = sites n b q := by
  rw [Witness.points_eq a.shape.dis,(mem_filter.mp r.partition).2.2.1]
  exact a.size

theorem HighRow.data (a : HighRow i f w r) (hb : 2 ≤ b) :
    OnResidue r.P r.V (sites n b q) (b-1) (f (b-1)) (edgeNumber b f) := by
  rw [← a.size]
  exact residue_data hb r.partition a.hist

theorem HighRow.same {s : Trial G b k room} {j : batch G b 0 q}
    (a : HighRow i f w r) (d : HighRow j f w s) (u : ℕ) :
    (Witness.classes r.P u).card = (Witness.classes s.P u).card := by
  by_cases h : u ∈ Ico 1 b
  · exact (a.hist u h).trans (d.hist u h).symm
  have hz (z : Trial G b k room) : Witness.classes z.P u = ∅ := by
    rw [Witness.classes,filter_eq_empty_iff]
    intro D hD he
    apply h
    rw [← he]
    exact (mem_filter.mp (mem_powerset.mp (mem_filter.mp z.partition).1 hD)).2
  rw [hz r,hz s]


end Response.Zigzag.Replica.Profile