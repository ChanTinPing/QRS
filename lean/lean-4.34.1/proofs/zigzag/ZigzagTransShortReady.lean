module

public import ZigzagTransSettings
public import ZigzagTransAverage
public import ZigzagTransSplit
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


set_option maxHeartbeats 1300000 in
theorem short_bound_from_settings {ε : ℝ} (z : Settings n (c+1) η ε) (G : Graph n) :
    ShortBound G c η ε := by
  intro K x j f g m room D Z a d p q sp sq hp hq ad ha hd slot cut F lo hi
  have r : ShortTest n x c j η := z.uniform _ _ ad
  have mask := a.close_sparse d ha hd slot (L := Witness.level x c)
    (by rw [hp.size]; exact cut)
  have size := Witness.level_room x c
  let Ω (σ : a.Site) (τ : d.Site) := a.closePairs d m D σ τ
  have forward := side_sum z.wide r q sp sq z.half z.scale z.overhead z.positive hp hq
    (z.paid r p sp hp d.V) size Ω (fun σ τ h => (mask σ τ h).1)
  have reverse := side_sum z.wide r p sq sp z.half z.scale z.overhead z.positive hq hp
    (z.paid r q sq hq a.V) size (fun τ σ => Ω σ τ) (fun τ σ h => (mask σ τ h).2)
  refine le_trans ?_ z.budget
  refine average_sides (sites Z a.V a.P) (sites Z d.V d.P) (siteMass Z a.P) (siteMass Z d.P)
    (siteMass_nn _ _) (siteMass_nn _ _) F
    (fun σ τ => side Z a.V d.V (a.blocksAt σ) d.P x f η τ)
    (fun τ σ => side Z d.V a.V (d.blocksAt τ) a.P x f η σ) Ω ?_ forward reverse
  intro σ hs τ ht
  exact split_side p.part q.part σ τ r.volume f η (F σ τ) (lo σ hs τ ht) (hi σ hs τ ht)

open Filter
theorem short_ready {u a : ℕ → ℕ} {ε : ℝ} (h : Peak u a (4/3)) (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ᶠ i in atTop, ShortWindow (u i) (a i) η ε := by
  obtain ⟨η,pos,budget,ev⟩ := settings h ep
  refine ⟨η,pos,budget,?_⟩
  filter_upwards [ev] with i r
  refine ⟨r.half,fun G c e => short_bound_from_settings ?_ G⟩
  rwa [← e]

#print axioms short_ready

end Response.Zigzag.Replica.FibreRepair.Transition
end
