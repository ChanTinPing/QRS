module

public import SATDotRayRecip
@[expose] public section
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000


def Good (l : List Entry) := ∀ a ∈ l, 0 < a.1 ∧ a.1 ≤ a.2.1
def root (a : Entry) := ((a.2.1-a.1:ℕ) : ℝ)/(a.2.1:ℝ)
def mon (a : Entry) (k : ℕ) := (a.2.2:ℝ)/10^22 * root a^k
def signed : List Entry → ℕ → ℝ
  | [],_ => 0
  | a::as',k => mon a k + signed as' k
def Traced (f : ℕ → ℝ) (N : ℤ) :=
  ∃ v : ℝ, HasSum f v ∧ v ≤ (N:ℝ)/10^86

theorem traceZero : Traced (fun _ => 0) 0 :=
  ⟨0, hasSum_zero, by norm_num⟩

theorem Traced.add {f g : ℕ → ℝ} {N M : ℤ} (h : Traced f N) (h' : Traced g M) :
    Traced (fun i => f i + g i) (N+M) := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨b,hc,hd⟩ := h'
  refine ⟨a+b,ha.add hc,?_⟩
  rw [Int.cast_add,add_div]
  exact add_le_add hb hd

theorem charge_ok (x y : ℤ) (p q g : ℕ) (hg : 0 < g) :
    10^42*x*y*(p:ℤ)*q ≤ ((charge x y p q g:ℤ)-off)*g := by
  let c := (10:ℤ)^42*x*y*(p:ℤ)*q
  let z := 10^42*x.natAbs*y.natAbs*p*q
  have hz : (z:ℤ) = |c| := by simp [z,c,abs_mul]
  change c ≤ _
  unfold charge
  dsimp only
  split_ifs with h
  · have hq : (z:ℤ) ≤ ((↑(z/g):ℤ)+1)*g := by
      have hx := Nat.lt_mul_div_succ z hg
      rw [mul_comm]
      exact_mod_cast hx.le
    rw [show (↑(off + z/g + 1):ℤ) - off = ↑(z/g)+1 by omega]
    exact le_trans ((le_abs_self c).trans hz.ge) hq
  · have hs : x*y ≤ 0 := by
      by_cases hx : x < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hx.le (by omega)
      · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hc : c ≤ 0 := by
      unfold c
      rw [mul_assoc ((10:ℤ)^42)]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs) (by positivity)) (by positivity)
    rw [abs_of_nonpos hc] at hz
    have hq : (↑(z/g):ℤ)*g ≤ (z:ℤ) := by exact_mod_cast Nat.div_mul_le_self z g
    have hm := mul_le_mul_of_nonneg_right (show -(↑(z/g):ℤ) ≤ (↑(off - z/g):ℤ)-off by omega)
      (show (0:ℤ) ≤ g by omega)
    rw [neg_mul] at hm
    exact (by omega : c ≤ -((↑(z/g):ℤ)*g)).trans hm

theorem inner_cons (a b : Entry) (bs : List Entry) :
    innerBill a (b::bs) = unitBill a b + innerBill a bs := by
  simp only [innerBill,unitBill,innerPay,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

theorem both_cons (s : List Entry) (a : Entry) (rs : List Entry) :
    bothBill s (a::rs) = innerBill a s + bothBill s rs := by
  simp only [bothBill,innerBill,bothPay,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

theorem singleTrace (a b : Entry)
    (ha : 0 < a.1 ∧ a.1 ≤ a.2.1) (hb : 0 < b.1 ∧ b.1 ≤ b.2.1) :
    Traced (fun k => mon a k * mon b k) (unitBill a b) := by
  have hx : 0 < a.2.1 := ha.1.trans_le ha.2
  have hy : 0 < b.2.1 := hb.1.trans_le hb.2
  have hm : (a.2.1-a.1)*(b.2.1-b.1) < a.2.1*b.2.1 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_lt_mul_of_pos_left (by omega) hx)
  have hg : 0 < G a b := Nat.sub_pos_of_lt hm
  have hg' : (0:ℝ) < G a b := by exact_mod_cast hg
  have he : 1-root a*root b = (G a b:ℝ) / ((a.2.1:ℝ)*b.2.1) := by
    rw [root,root,G,Nat.cast_sub hm.le,Nat.cast_mul,Nat.cast_mul]
    field_simp
  have hr : root a*root b < 1 := sub_pos.mp (by rw [he]; positivity)
  have hz := (hasSum_geometric_of_lt_one (by unfold root;positivity) hr).mul_left
    ((a.2.2:ℝ)/10^22 * ((b.2.2:ℝ)/10^22))
  refine ⟨_,hz.congr_fun ?_,?_⟩
  · intro k
    rw [mon,mon,mul_pow]
    ring
  · have h : C a b ≤ unitBill a b * (G a b:ℤ) := by
      exact charge_ok _ _ _ _ _ hg
    have h' : (C a b:ℝ) ≤ (unitBill a b:ℝ) * (G a b:ℝ) := by exact_mod_cast h
    rw [he]
    rw [C] at h'
    push_cast at h'
    field_simp
    linarith only [h']

theorem innerTrace (a : Entry) (ha : 0 < a.1 ∧ a.1 ≤ a.2.1)
    (l : List Entry) (hl : Good l) :
    Traced (fun k => mon a k * signed l k) (innerBill a l) := by
  induction l with
  | nil => simpa only [signed,mul_zero,innerBill,innerPay,List.length_nil,Nat.cast_zero,zero_mul,sub_zero] using traceZero
  | cons b bs ih =>
    simp only [signed,mul_add,inner_cons]
    exact (singleTrace a b ha (hl b (List.mem_cons_self ..))).add
      (ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)))

theorem tableTrace (r s : List Entry) (hr : Good r) (hs : Good s) :
    Traced (fun k => signed r k * signed s k) (bothBill s r) := by
  induction r with
  | nil => simpa only [signed,zero_mul,bothBill,bothPay,List.length_nil,Nat.cast_zero,zero_mul,sub_zero] using traceZero
  | cons a rs ih =>
    simp only [signed,add_mul,both_cons]
    exact (innerTrace a (hr a (List.mem_cons_self ..)) s hs).add
      (ih (fun c hc => hr c (List.mem_cons_of_mem _ hc)))

theorem finitePrice (k : ℕ) : ∑ i ∈ range k, signed mixture i^2 ≤ (0.000000057:ℝ)^2 := by
  have hm : Good mixture := by
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp inRange a ha)
  obtain ⟨x,hx,h⟩ := tableTrace mixture mixture hm hm
  simp only [←sq] at hx
  apply ((hx.summable.sum_le_tsum (range k) (fun _ _ => sq_nonneg _)).trans hx.tsum_eq.le).trans
  apply h.trans
  have hp : (bothBill mixture mixture:ℝ) ≤ 57^2 * 10^68 := by exact_mod_cast repay
  linarith only [hp]

#print axioms finitePrice
end Response.SATModel.Field.Mesh.Ray
