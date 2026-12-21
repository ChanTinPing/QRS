module

public import Response.SATGraph.PortChange
@[expose] public section

/-!
# A finite typed factory at a prescribed density

Each public block specifies the inventory of the *right* variable
sockets. On the left there are u triples. Both printed banks are
reindexed by the same structured equivalence. The number of isolated
variables is implicit in the inventory, not part of its public type.
-/

open scoped Classical Topology
open Finset Filter Response.ER Response.ER.Probe Response.SATModel
noncomputable section
namespace Response.SATGraph

def population (α : ℝ) (u t : ℕ) := ⌊(t^400*u:ℕ) / α⌋₊ + 1

structure PaperFactory (α : ℝ) where
  A : Type
  X : Type
  D : Type
  [fa : Fintype A]
  [fx : Fintype X]
  [fd : Fintype D]
  [ne : Nonempty A]
  u : ℕ
  [positive : NeZero u]
  sampler : Slate.Garden A X D (u*3)
  assign : ∀ t : ℕ, (Fin (t^400) → D) → Inventory (population α u t) (t^400*u)

attribute [instance] PaperFactory.fa PaperFactory.fx PaperFactory.fd PaperFactory.ne
  PaperFactory.positive

namespace PaperFactory
variable {α Ψ : ℝ} (F : PaperFactory α)

abbrev Tag (t : ℕ) := Fin (t^400) → F.D

def tags (t : ℕ) := F.sampler.publicLaw (t^400)

def graph (t : ℕ) (x : F.Tag t) :=
  push (F.sampler.sampleGraph t x) (moveGraph (layout3 (t^400) F.u))

def short (t : ℕ) (a : Shape) :=
  avg (F.tags t) fun x => shortShape α (F.assign t x) a

def repairs (t : ℕ) :=
  publicLoss (F.assign t) (F.tags t) (F.graph t) / population α F.u t

def bill (t : ℕ) :=
  avg (F.tags t) (fun x => flatCost (F.graph t x)) / population α F.u t

def ratio (t : ℕ) := (↑(t^400 * F.u : ℕ) : ℝ) / population α F.u t

theorem bill_eq {t : ℕ} (ht : 0 < t) :
    F.bill t = F.sampler.sampleCost t * F.ratio t / F.u := by
  have hp : 0 < F.u := NeZero.pos _
  simp only [bill,tags,graph,flat_rename,Slate.Garden.sampleCost,ratio,Nat.cast_mul]
  have hN : 0 < (↑(t^400 : ℕ):ℝ) := by positivity
  field_simp


theorem clauses_grow : Tendsto (fun t : ℕ => (↑(t^400*F.u : ℕ) : ℝ)) atTop atTop := by
  simp only [Nat.cast_mul,Nat.cast_pow]
  exact Tendsto.atTop_mul_const (Nat.cast_pos.mpr (NeZero.pos F.u))
    ((tendsto_pow_atTop (by decide : 400 ≠ 0)).comp tendsto_natCast_atTop_atTop)

theorem population_grows (ha : 0 < α) :
    Tendsto (population α F.u) atTop atTop := by
  apply tendsto_atTop_mono (f := fun t => ⌊(t^400*F.u:ℕ) / α⌋₊)
    (fun _ => Nat.le_succ _)
  exact tendsto_nat_floor_atTop.comp (F.clauses_grow.atTop_div_const ha)

theorem density (ha : 0 < α) : Tendsto F.ratio atTop (𝓝 α) := by
  have hc := (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr ha.le)).comp F.clauses_grow
  have h1 := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp F.clauses_grow
  have hl : Tendsto (fun t => (population α F.u t:ℝ)/↑(t^400*F.u:ℕ)) atTop (𝓝 α⁻¹) := by
    simpa only [Function.comp_def,population, Nat.cast_add,Nat.cast_one, add_div,
      one_div, div_eq_inv_mul,add_zero,mul_add,mul_one] using hc.add h1
  unfold ratio
  simpa only [inv_div,inv_inv] using hl.inv₀ (inv_ne_zero ha.ne')

theorem holes_vanish (ha : 0 < α) :
    Tendsto (fun t : ℕ => (↑(t^300:ℕ) : ℝ) / population α F.u t) atTop (𝓝 0) := by
  have hr := F.density ha
  have hh := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hl := (hr.mul hh).div_const (F.u:ℝ)
  simp only [mul_zero,zero_div] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have hu := NeZero.pos F.u
  simp only [Function.comp_def, ratio,Nat.cast_mul,Nat.cast_pow]
  rw [show 400 = 300+100 from rfl, pow_add]
  field_simp

theorem bill_bound (ha : 0 < α) (hb : 0 ≤ Ψ)
    (h : F.sampler.FixedBound (Ψ*F.u/α)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, F.bill t ≤ Ψ+ε := by
  have hu : (0:ℝ) < F.u := Nat.cast_pos.mpr (NeZero.pos _)
  have hh := F.sampler.ordinary_fixed (div_nonneg (mul_nonneg hb hu.le) ha.le) h
    (δ:=ε/2 * F.u/α) (by positivity)
  have heq : (Ψ*F.u/α+ε/2*F.u/α)*α / F.u = Ψ+ε/2 := by field_simp
  have hl := ((F.density ha).const_mul (Ψ*F.u/α+ε/2*F.u/α)).div_const (F.u:ℝ)
  rw [heq] at hl
  filter_upwards [hh,hl.eventually (gt_mem_nhds (show Ψ+ε/2 < Ψ+ε by linarith)),
    eventually_gt_atTop (0:ℕ)] with t ht hv ht0
  rw [F.bill_eq ht0]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by unfold ratio; positivity)) hu.le).trans
      (le_of_lt hv)

end PaperFactory

end Response.SATGraph
