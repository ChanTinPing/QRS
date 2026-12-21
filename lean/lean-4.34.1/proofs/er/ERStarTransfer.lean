module

public import ERStarLaw
public import ERLocalFactory
@[expose] public section

/-! A latent finite experiment only has to control the public
port walk. The success test pays the packing failure separately
under the unconditioned independent public draw. -/
noncomputable section
namespace Response.ERLower.Macro
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {d : ℝ} {k i : ℕ} {K : ℕ → ℕ} {H : ℕ → ℕ}

def rootRate (h r : ℕ) (z : Draw d K i) (s : MarkedSample (M d (K i) i) k) : ℝ :=
  (aliveCount h r (starNames z) s : ℝ) / (M d (K i) i:ℝ)

def risk (h r : ℕ) (z : Draw d K i) (s : MarkedSample (M d (K i) i) k) : ℝ :=
  if starOK z s ∧ glued h s then rootRate h r z s else 1

theorem charge_le_size {V : Type} [DecidableEq V] {m : ℕ} (h r : ℕ)
    (w : PairWord V m) (s : MarkedSample m k) : charge h r w s ≤ m := by
  unfold charge
  split
  · exact (card_le_univ _).trans_eq (Fintype.card_fin m)
  · exact le_rfl

theorem rootRate_eq (h r : ℕ) (z : Draw d K i) (s : MarkedSample (M d (K i) i) k) :
    (M d (K i) i:ℝ) * rootRate h r z s = (aliveCount h r (starNames z) s:ℝ) := by
  by_cases hm : M d (K i) i = 0
  · have h0 : aliveCount h r (starNames z) s ≤ 0 :=
      (card_le_univ _).trans_eq ((Fintype.card_fin _).trans hm)
    rw [Nat.eq_zero_of_le_zero h0]
    simp only [hm,Nat.cast_zero,zero_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast hm)

theorem charge_le_risk [NeZero k] (h r : ℕ) (z : Draw d K i)
    (s : MarkedSample (M d (K i) i) k) :
    (charge h r (word d K i z) s:ℝ) ≤ (M d (K i) i:ℝ) *
      (risk h r z s + factoryBad (blocks d (K i) i) (word d K i) z) := by
  have bound : (charge h r (word d K i z) s:ℝ) ≤ M d (K i) i :=
    Nat.cast_le.mpr (charge_le_size _ _ _ _)
  unfold factoryBad
  split
  next ok =>
    rw [add_zero,risk]
    split
    next good =>
      rw [rootRate_eq]
      exact Nat.cast_le.mpr (charge_le_alive h r _ _ (same_names z ok) s
        (valid z s good.1) good.2)
    simpa only [mul_one] using bound
  have hn : 0 ≤ risk h r z s := by unfold risk rootRate; split <;> positivity
  exact bound.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left hn))

variable (hd : 0 < d) (K : ℕ → ℕ)
    (Q : ∀ i, Draw d K i → Probe.Law (ObservedPairs (M d (K i) i) (H i)))
    {Ω : ∀ i, Draw d K i → Type} [∀ i z, Fintype (Ω i z)]
    (P : ∀ i z, Probe.Law (Ω i z))
    (mark : ∀ i z, Ω i z → MarkedSample (M d (K i) i) k)
    (proj : ∀ i z, push (P i z) (fun x => observe (H i) (mark i z x)) = Q i z)

def Tail (H : ℕ → ℕ) :=
  ∀ t : ℝ, 0 < t → ∃ r : ℕ, ∀ᶠ i in atTop,
    avg (tensor (q hd (K i) i)) (fun z => avg (P i z)
      (fun x => risk (H i) r z (mark i z x))) ≤ t

variable [NeZero k]
    (hB : Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0))
    (hK : Tendsto K atTop atTop)

include proj hB hK in
theorem local_of_tail (hTail : Tail hd K P mark H) : Local hd K Q k := by
  intro t ht
  let a := t/d
  have ha : 0 < a := div_pos ht hd
  obtain ⟨r,h⟩ := hTail a ha
  refine ⟨r,?_⟩
  filter_upwards [h,(packed_limit hd K hB hK).eventually (gt_mem_nhds ha)] with i hi hb
  refine ⟨fun z => push (P i z) (mark i z),fun z => ?_,?_⟩
  · rw [← proj i z]
    apply law_ext
    intro f
    simp only [avg_push]
  simp only [avg_push]
  refine (Probe.mono _ fun z => Probe.mono _ fun x =>
    charge_le_risk (H i) r z (mark i z x)).trans ?_
  simp only [Probe.scale,Probe.add,avg_const]
  refine (mul_le_mul_of_nonneg_left (add_le_add hi hb.le) (Nat.cast_nonneg _)).trans ?_
  have size := sub_nonneg.mp (size_bounds hd (K i) i).1
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos (host i) : 0 < (host i:ℝ))] at size
  have bound := mul_le_mul_of_nonneg_left size ha.le
  have ta : a*d = t := div_mul_cancel₀ _ hd.ne'
  rw [← mul_assoc a d,ta] at bound
  linarith only [bound]

include proj hB hK in
theorem raw_stars
    (hCost : Tendsto (fun i => avg (tensor (q hd (K i) i)) (fun z =>
      flatCost (Q i z)) / (host i:ℝ)) atTop (𝓝 0))
    (hH : Tendsto (fun i => (H i:ℝ)/host i) atTop (𝓝 0))
    (hTail : Tail hd K P mark H) : RawRepair k d :=
  raw_local hd K Q hB hK hCost hH (local_of_tail hd K Q P mark proj hB hK hTail)

#print axioms local_of_tail
#print axioms raw_stars
end Response.ERLower.Macro
