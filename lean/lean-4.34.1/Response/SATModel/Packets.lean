module

public import Response.SATModel.Crossing
@[expose] public section

/-!
# Mass-zero packets on the positive square

The shifted fields will only need to be tested against a finite packet.
No probability law on Hilbert-space-valued random operators is required.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finsupp Finset
open ER (Law UnitInterval)
open SAT (Input fullValue)
open scoped RealInnerProductSpace

namespace Packet

abbrev Spot := {p : Input // Pos p}
abbrev Bag := Spot →₀ ℝ
abbrev Sample := Probe →₀ ℝ

def dot (u : Spot) : Bag := single u 1
def base : Spot := ⟨(fullValue,fullValue),zero_lt_one,zero_lt_one⟩
def wall (b : Bool) (p : Probe) : Spot :=
  if b then ⟨(p.val,fullValue),p.property,zero_lt_one⟩
  else ⟨(fullValue,p.val),zero_lt_one,p.property⟩
def place (u v : Spot) : Spot := ⟨step u.val v.val,u.property.step v.property⟩

def shift (u : Spot) := linearCombination ℝ (fun v => dot (place u v))
def count := linearCombination ℝ (fun _ : Spot => (1:ℝ))
def G := Bridge.form (fun x y : Spot => cost 1 x.val y.val)

theorem G_sym (x y : Bag) : G x y = G y x :=
  Bridge.symmetric (fun _ _ => cost_symm _ _) x y

theorem G_dot (u v : Spot) : G (dot u) (dot v) = cost 1 u.val v.val := by
  simp only [G,Bridge.form,dot,linearCombination_single,one_smul]

@[simp] theorem count_dot (u : Spot) : count (dot u) = 1 := by
  simp only [count,dot,linearCombination_single,one_smul]

@[simp] theorem shift_dot (u v : Spot) : shift u (dot v) = dot (place u v) := by
  change linearCombination ℝ _ (single v 1) = _
  rw [linearCombination_single,one_smul]

theorem count_shift (u : Spot) (x : Bag) : count (shift u x) = count x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x c =>
    rw [shift,linearCombination_single,map_smul,count_dot,count,linearCombination_single]

theorem count_sum (x : Bag) : ∑ i : x.support,x i = count x := by
  rw [sum_coe_sort x.support (fun i => x i),count,linearCombination_apply]
  simp [Finsupp.sum]

theorem G_pos {x : Bag} (h : count x = 0) : 0 ≤ G x x := by
  rw [G,Bridge.value_diag]
  exact energy_nonneg (c:=fun i : x.support => x i) (x:=fun i : x.support => i.val.val)
    ((count_sum x).trans h) (fun i => i.val.property) (by simp)

theorem G_pull {ι : Type} (f : ι → Bag) (x y : ι →₀ ℝ) :
    G (linearCombination ℝ f x) (linearCombination ℝ f y) =
    Bridge.form (fun i j => G (f i) (f j)) x y := by
  unfold Bridge.form
  simp only [linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem G_shift (u : Spot) {x : Bag} (h : count x = 0) :
    G (shift u x) (shift u x) ≤ G x x := by
  rw [shift,G_pull]
  simp only [G_dot]
  rw [Bridge.value_diag,G,Bridge.value_diag]
  exact contraction (c:=fun i : x.support => x i) (x:=fun i : x.support => i.val.val)
    ((count_sum x).trans h) (fun i => i.val.property) u.property

theorem G_cauchy {x y : Bag} (hx : count x = 0) (hy : count y = 0) :
    (G x y)^2 ≤ G x x * G y y := by
  apply quadratic_price
  intro r
  have h : count (r • x + y) = 0 := by simp [hx,hy]
  have hh := G_pos h
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,G_sym y x] at hh
  linarith only [hh]


def spoke (b : Bool) (p : Probe) := dot (wall b p) - dot base
def pair (p : Probe) := spoke true p + spoke false p
def ray (b : Bool) := linearCombination ℝ (spoke b)
def both := linearCombination ℝ pair

theorem spoke_same (b : Bool) (p q : Probe) : G (spoke b p) (spoke b q) =
    hitCost p.val q.val := by
  simp only [spoke,map_sub,LinearMap.sub_apply,G_dot]
  cases b <;> simp [wall,base,cost,join,SAT.fullValue,hitCost] <;>
    ring_nf

theorem spoke_cross (p q : Probe) : G (spoke true p) (spoke false q) = 0 := by
  simp only [spoke,map_sub,LinearMap.sub_apply,G_dot]
  simp [wall,base,cost,join,SAT.fullValue]

theorem pair_pair (p q : Probe) : G (pair p) (pair q) = 2*hitCost p.val q.val := by
  simp only [pair,map_add,LinearMap.add_apply,spoke_same,spoke_cross,
    G_sym (spoke false p) (spoke true q)]
  ring

theorem ray_size (b : Bool) (x : Sample) :
    G (ray b x) (ray b x) = ‖Bridge.combine atom x‖^2 := by
  rw [ray,G_pull]
  simp only [spoke_same]
  rw [Bridge.value_diag]
  exact norm_comb x

theorem both_size (x : Sample) :
    G (both x) (both x) = 2 * ‖Bridge.combine atom x‖^2 := by
  rw [both,G_pull]
  simp only [pair_pair]
  rw [Bridge.value_diag,← norm_comb x,bill,bill,quad,quad]
  simp only [kernel,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ray_zero (b : Bool) (x : Sample) : count (ray b x) = 0 := by
  simp only [ray,linearCombination_apply,Finsupp.sum,map_sum,map_smul,spoke,
    map_sub,count_dot,sub_self,smul_zero,sum_const_zero]

theorem both_zero (x : Sample) : count (both x) = 0 := by
  simp only [both,linearCombination_apply,Finsupp.sum,map_sum,map_smul,pair,
    map_add,spoke,map_sub,count_dot,sub_self,add_zero,smul_zero,sum_const_zero]

#print axioms G_shift
#print axioms both_size
end Packet
end Response.SATModel.Field
