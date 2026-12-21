module

public import ZigzagRepairNextClipEdge
@[expose] public section

/-! Quadratic single-mass estimate on the actual residue, allowing a
varying power between one and two. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology
variable {x f : ℕ} {V : Block n} {P : Finset (Block n)} {θ β H v : ℝ}


def drift (x k b : ℕ) :=
  -(topTilt x k b)*(k:ℝ) - topTilt x k b*expected x b

def bandError (b : ℕ) := 40*(b:ℝ)^2 + 2

def thermal (P : Finset (Block n)) (V : Block n) (x b k f : ℕ) (v : ℝ) :=
  let θ := lowSingleField x k b f 1
  let β := topTilt x k b
  |log (singleMass P V b (v*θ) (v*β)) -
    (-(f:ℝ)*log 2 + v*drift x k b + v^2/2*topPoissonMean x k b)| ≤ bandError b

theorem thermal_of_approx (h : OnResidue P V x b k f) (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k)
    (vp : 0 ≤ v) (vh : v ≤ 2)
    (law : let θ := v * lowSingleField x k b f 1
           let γ := v * topTilt x k b
           |log (singleMass P V b θ γ) - taggedEffectiveExponent (internal P)
             (patch (inside V) θ) (residueTagProb (b:=b) V γ)| ≤ 1)
    (err : let t := v * topTilt x k b
           |exp (-t) - (1-t+t^2/2)| * expected x b ≤ 1) :
    thermal P V x b k f v := by
  let θ := lowSingleField x k b f 1
  let β := topTilt x k b
  let z := 1-exp (-(v*β))
  let t := v*θ/2 + edgePrice b x z
  have a := single_effective h.sub h.dis h.cap hb (v*θ) (v*β)
  dsimp only at a law err
  rw [a] at law
  unfold residueBase at law
  rw [h.edges,h.top,inside_size,h.size] at law
  have edge := edge_shift h hb hx hk vp vh
  have rem := edge_remainder h edge.1 edge.2
  have eq : β^2 * expected x b = topPoissonMean x k b := by
    unfold β
    rw [sq,mul_assoc,topTilt_mul_expected hk hx,topTilt,div_mul_cancel₀ _ (by positivity)]
  have tr : |(exp (-(v*β)) - (1-v*β+(v*β)^2/2))*expected x b| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ expected x b by unfold expected; positivity)]
    exact err
  unfold thermal bandError drift
  dsimp only
  rw [←eq]
  unfold β at tr ⊢
  unfold θ β at law
  rw [abs_le] at law rem tr ⊢
  constructor <;> linarith only [law.1,law.2,rem.1,rem.2,tr.1,tr.2]

#print axioms thermal_of_approx
end Witness

end Response.Zigzag.Replica.FibreRepair
