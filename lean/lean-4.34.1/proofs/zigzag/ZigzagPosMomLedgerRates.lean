module

public import ZigzagPosMomLedger
@[expose] public section

/-! Exponents of the deterministic error terms at the critical peak. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

variable {N B : ℕ → ℕ} (h : Peak N B (4/3))
include h

theorem fieldCap_rate : OrderAt N (fun i => fieldCap (N i) (B i)) (-0.2) := by
  have x := OrderAt.base h.large
  have r := x.power (-0.95)
  have two := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have u := (two.mul (x.mul (h.small.nat 2))).add (x.power 1.35) h.large
  have a := (((x.nat 2).mul (r.nat 4)).add (u.mul (r.nat 2)) h.large).add (x.power (-0.2)) h.large
  convert a using 1 <;> first | rfl | norm_num [max_def]

theorem principalCap_rate : OrderAt N (fun i => principalCap (N i) (B i)) (-0.1) := by
  have x := OrderAt.base h.large
  have two := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have eight := OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)
  have a := two.div h.dyadic
  have u := two.mul (x.mul (h.small.nat 2))
  have p := ((h.small.nat 2).mul (x.power (-0.95))).add (eight.mul a) h.large
  have t := (p.mul (u.mul (coef_rate h))).add (eight.mul (x.power (-0.1))) h.large
  convert t using 1 <;> first | rfl | norm_num [max_def]

theorem deficitCap_rate : OrderAt N (fun i => deficitCap (N i) (B i)) (-0.1) := by
  have x := OrderAt.base h.large
  have two := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have a := two.div h.dyadic
  have p := (fieldCap_rate h).add (principalCap_rate h) h.large
  have u := (p.add ((x.mul h.small).mul a) h.large).add ((two.mul (x.mul x)).mul (a.nat 2)) h.large
  have t := u.add (two.mul (x.power (-0.1))) h.large
  convert t using 1 <;> first | rfl | norm_num [max_def]

theorem starCap_rate {p : ℝ} {m : ℕ → ℝ} (hm : OrderAt N m p) :
    OrderAt N (fun i => starCap (N i) (B i) (m i)) (max 0.4 p - 1) := by
  have x := OrderAt.base h.large
  have two := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have four := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have a := two.div h.dyadic
  have u := (two.mul (x.mul (h.small.nat 2))).add (x.power 1.35) h.large
  have l := ((two.mul (x.power 0.4)).add hm h.large).mul x
  have q := (two.mul x).mul x
  have t := (((l.add ((two.mul x).mul h.small) h.large).add (u.mul four) h.large).mul a).add
    (q.mul ((h.small.mul (x.power (-0.95))).mul a)) h.large
  have v := ((h.small.nat 2).mul four).mul (four.mul a)
  have z := (q.mul a).add (two.mul (h.amount.add (x.power 0.7) h.large)) h.large
  have result := t.add (v.mul z) h.large
  convert result using 1
  all_goals first | rfl | (norm_num; grind)

end Response.Zigzag.Replica.FibreRepair.Transition
