module

public import Response.SATModel.Widths
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def pilotRead (k : ℕ) := Batch.sumNat Prod.snd
  (fun p => splitPower (hitNat Q p.1) k) pilot

def width (k : ℕ) := Q^part k * 10^18

def ticks (k : ℕ) := 10^20*pilotRead k/width k

theorem tick_below (k : ℕ) (hk : k ≤ 12000) :
    Below (hit trial k) ((ticks k:ℝ)/10^20) 0.00000000000000000003 := by
  have hq : 0 < Q := by decide
  have hcost : (((k%32:ℕ):ℝ)+33*((k/32:ℕ):ℝ))/Q ≤ 0.00000000000000000002 := by
    have h1 : ((k%32:ℕ):ℝ) ≤ 31 := by exact_mod_cast (show k%32 ≤ 31 by omega)
    have h2 : ((k/32:ℕ):ℝ) ≤ 375 := by exact_mod_cast (show k/32 ≤ 375 by omega)
    unfold Q;linarith
  have ht (p : Slot) := ((survival_round p.1).window32 hq k).weaken hcost
  have hb (p : Slot) : Below ((1-(position p.1).val)^k)
      ((splitPower (hitNat Q p.1) k:ℝ)/((Q^part k:ℕ):ℝ))
      0.00000000000000000002 := by
    rw [Nat.cast_pow]
    exact ht p
  have hr : Below (hit trial k) ((pilotRead k:ℝ)/width k)
      0.00000000000000000002 := by
    have h := (pack pilot).aggregate (pow_pos hq _) pilot_pos hb
    rw [show (pack pilot).mass = 10^18 from pilot_mass] at h
    rw [hit,trial,law_eval,pilot_mass]
    exact h
  have hf := Below.floor (show 0 < (10:ℕ)^20 by decide) (v:=10^20*pilotRead k)
    (show 0 < width k by unfold width Q; positivity) (hr.under.trans hr.up)
    (by rw [Nat.cast_mul,mul_div_assoc])
  have hh := hr.indirect hf
  rw [show 10^20*pilotRead k/width k=ticks k from rfl] at hh
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh.weaken (by norm_num)

/-- Upward integer charge at denominator 10^40 over the complete
interpolation hull. We never compare rounded probabilities directly. -/
def tickGap (j : ℕ) :=
  let edge := walls j
  let y := ticks j
  max (edge.2^2-y) (y+3-edge.1^2)
def fee (j : ℕ) := tickGap j ^ 2 / j + 1

theorem tick_gap (j : ℕ) (hj : j ≤ 12000) {P : Law} (hp : P ∈ Box) :
    10^20 * |moment P j ^ 2 - hit trial j| ≤ (tickGap j:ℝ) := by
  obtain ⟨h₁,h₂⟩ := wall_bound hp j
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  have hu := pow_le_pow_left₀ (mul_nonneg (by norm_num) (moment_mem P j).1) h₂ 2
  have hr := tick_below j hj
  have up : (walls j).2^2 ≤ ticks j + tickGap j := by
    rw [add_comm,←Nat.sub_le_iff_le_add];exact le_max_left _ _
  have dn : ticks j+3 ≤ (walls j).1^2 + tickGap j := by
    rw [add_comm _ (tickGap j),←Nat.sub_le_iff_le_add];exact le_max_right _ _
  have up' : ((walls j).2:ℝ)^2 ≤ (ticks j:ℝ)+(tickGap j:ℝ) := by exact_mod_cast up
  have dn' : (ticks j:ℝ)+3 ≤ ((walls j).1:ℝ)^2 + (tickGap j:ℝ) := by exact_mod_cast dn
  rw [← abs_of_pos (by norm_num : (0:ℝ)<10^20),← abs_mul,abs_le]
  constructor <;> linarith only [hl,hu,up',dn',hr.cost,hr.under]

#print axioms tick_gap
end Response.SATModel.Field.Mesh
