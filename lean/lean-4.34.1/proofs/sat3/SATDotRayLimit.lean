module

public import SATDotRayFinite
public import SATDotRaySlit
public import Mathlib.Order.Filter.AtTopBot.Prod
@[expose] public section

/-! Negative arm closure. Both slits are read against all actual columns;
the norm comparison is never applied to a formally infinite matrix. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset Filter Topology
set_option maxHeartbeats 800000
abbrev Vec := ℕ → ℕ → ℝ

def crop (m n : ℕ) (x : Vec) : Vec :=
    fun i j => if i<m ∧ j<n then x i j else 0
def short (x : Vec) : Vec := fun i j => if 96 ≤ i ∧ j<26 then x i j else 0
def long (x : Vec) : Vec := fun i j => if 26 ≤ j then x i j else 0
def joint (x : Vec) : Vec := fun i j => short x i j + long x i j
def readFull (m n : ℕ) (x h : Vec) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range n, x i j * h i j / weight i
def readMatrix (m n : ℕ) (x : Vec) : Vec :=
  fun s t => ∑ i ∈ range m, ∑ j ∈ range n, matrix s t i j * x i j
def FullRows (x h : Vec) : Prop := ∀ i j,
  HasSum (fun p : ℕ × ℕ => matrix i j p.1 p.2 * x p.1 p.2) (h i j)
def bill (S T : ℝ) := (S+T)*(0.008634*S+0.039045*T)

theorem crop_sum {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k)
    (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range k, ∑ j ∈ range k, if i<m ∧ j<n then f i j else 0) =
      ∑ i ∈ range m, ∑ j ∈ range n, f i j := by
  rw [←sum_subset (f := fun i => ∑ j ∈ range k, if i<m ∧ j<n then f i j else 0) (range_mono hm)]
  · refine sum_congr rfl ?_
    intro i hi
    rw [←sum_subset (f := fun j => if i<m ∧ j<n then f i j else 0) (range_mono hn)]
    · exact sum_congr rfl fun j hj => ite_eq_left ⟨mem_range.mp hi,mem_range.mp hj⟩
    · intro j _ hj
      exact ite_eq_right (fun hh => hj (mem_range.mpr hh.2))
  · intro i _ hi
    exact sum_eq_zero fun j _ => ite_eq_right (fun hh => hi (mem_range.mpr hh.1))

theorem crop_energy {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k) (x : Vec) :
    energy k k (crop m n x) = energy m n x := by
  simp only [energy,crop,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    ite_div,zero_div]
  exact crop_sum hm hn _

theorem crop_right {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k) (x y : Vec) :
    charge k k x (crop m n y) = readFull m n y (readMatrix k k x) := by
  change readFull k k (crop m n y) (readMatrix k k x) = _
  simp only [readFull,crop,ite_mul,zero_mul,ite_div,zero_div]
  exact crop_sum hm hn _

theorem crop_left {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k) (x : Vec) :
    readMatrix k k (crop m n x) = readMatrix m n x := by
  funext i j
  simp only [readMatrix,crop,mul_ite,mul_zero]
  exact crop_sum hm hn _

theorem swap_charge (k : ℕ) (x y : Vec) :
    charge k k x y = charge k k y x := by
  simp only [charge,mul_sum,sum_div]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
    enter [2,b]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  have h : matrix c d a b / weight c = matrix a b c d / weight a :=
    branch_swap Arms.w Arms.v Arms.v (fun a => -Arms.v a)
      (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _ _
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linear_combination (y c d * x a b) * h

theorem decompose (x : Vec) (i j : ℕ) :
    x i j = crop 96 26 x i j + joint x i j := by
  unfold crop joint short long
  split_ifs <;> first | ring1 | omega

theorem split_input (k : ℕ) (x y : Vec) :
    charge k k x y = charge k k (crop 96 26 x) y + charge k k (joint x) y := by
  have he : x = fun i j => crop 96 26 x i j + joint x i j := funext fun i => funext fun j => decompose x i j
  conv_lhs => rw [he]
  simp only [charge,mul_add,sum_add_distrib,add_div]

theorem row_limit {x h : Vec} (hr : FullRows x h) (m n : ℕ) (y : Vec) :
    Tendsto (fun k => charge k k x (crop m n y)) atTop (𝓝 (readFull m n y h)) := by
  have hp : Tendsto (fun k => range k ×ˢ range k) atTop atTop :=
    tendsto_finsetProd_atTop.comp (by rw [←prod_atTop_atTop_eq]; exact tendsto_finset_range.prodMk tendsto_finset_range)
  have hh (i j : ℕ) : Tendsto (fun k => readMatrix k k x i j) atTop (𝓝 (h i j)) := by
    simpa only [Function.comp_def,sum_product,readMatrix] using (hr i j).comp hp
  apply Tendsto.congr' (f₁:=fun k => readFull m n y (readMatrix k k x))
  · filter_upwards [eventually_ge_atTop m,eventually_ge_atTop n] with k hm hn
    exact (crop_right hm hn x y).symm
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_const_nhds.mul (hh i j)).div_const _

#print axioms row_limit

variable {S T C : ℝ} {x h : Vec}

theorem slit_energy (x : Vec) (k : ℕ) : energy k k (joint x) =
    energy k k (short x) + energy k k (long x) := by
  simp only [energy,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j<26
  · simp [joint,long,Nat.not_le.mpr h]
  · simp [joint,short,h]

theorem pass_in (hr : FullRows x h) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (es : ∀ k, energy k k (short x) ≤ S^2)
    (et : ∀ k, energy k k (long x) ≤ T^2) (k : ℕ) :
    readFull k k (joint x) (readMatrix 96 26 x) - bill S T ≤ readFull k k (joint x) h := by
  apply ge_of_tendsto (row_limit hr k k (joint x))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 96] with l kl hl
  have ey : energy l l (crop k k (joint x)) ≤ (S+T)^2 := by
    rw [crop_energy kl kl,slit_energy]
    linarith only [es k,et k,mul_nonneg hS hT]
  have hs : Tail (short x) 96 := fun i j hj => ite_eq_right (by omega)
  have ht : Tail (long x) 26 := fun i j hj => ite_eq_right (by omega)
  have hb : |charge l l (joint x) (crop k k (joint x))| ≤ bill S T :=
    on_slits hs ht hS hT (es l) (et l) ey
  rw [split_input l x,crop_right kl kl (crop 96 26 x),crop_left hl (by omega)]
  linarith only [(abs_le.mp hb).1]

theorem pass_out (hr : FullRows x h) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (es : ∀ k, energy k k (short x) ≤ S^2)
    (et : ∀ k, energy k k (long x) ≤ T^2)
    (hc : ∀ᶠ k in atTop, readFull k k (joint x) h ≤ C) :
    readFull 96 26 x h ≤ readFull 96 26 x (readMatrix 96 26 x) + C + bill S T := by
  apply le_of_tendsto (row_limit hr 96 26 x)
  filter_upwards [hc,eventually_ge_atTop 96] with k hck hk
  have hk' : 26 ≤ k := by omega
  rw [split_input k x,crop_right hk hk' (crop 96 26 x),crop_left hk hk',
    swap_charge]
  change _ + readFull k k (joint x) (readMatrix k k (crop 96 26 x)) ≤ _
  rw [crop_left hk hk']
  linarith only [pass_in hr hS hT es et k,hck]

theorem split_total (x h : Vec) {k : ℕ} (hk : 96 ≤ k) :
    readFull k k x h = readFull 96 26 x h + readFull k k (joint x) h := by
  have he : x = fun i j => crop 96 26 x i j + joint x i j :=
    funext fun i => funext fun j => decompose x i j
  conv_lhs => rw [he]
  simp only [readFull,add_mul,add_div,sum_add_distrib]
  apply congrArg (fun a : ℝ => a + ∑ i ∈ range k, ∑ j ∈ range k, joint x i j * h i j / weight i)
  simp only [crop,ite_mul,zero_mul,ite_div,zero_div]
  exact crop_sum hk (by omega : 26≤k) _

theorem signed_price (hr : FullRows x h) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (es : ∀ k, energy k k (short x) ≤ S^2)
    (et : ∀ k, energy k k (long x) ≤ T^2)
    (hc : ∀ᶠ k in atTop, readFull k k (joint x) h ≤ C) :
    ∀ᶠ k in atTop, readFull k k x h ≤ charge 96 26 x x + 2*C + bill S T := by
  filter_upwards [hc,eventually_ge_atTop 96] with k hck hk
  rw [split_total x h hk]
  change _ ≤ readFull 96 26 x (readMatrix 96 26 x) + 2*C + bill S T
  linarith only [hck,pass_out hr hS hT es et hc]

#print axioms signed_price
end Response.SATSign.Middle.NorthFinite.Atom.Flux

