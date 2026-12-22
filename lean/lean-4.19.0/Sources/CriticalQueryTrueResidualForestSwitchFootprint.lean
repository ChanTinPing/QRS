module

public import CriticalQueryTrueResidualForestGuardedEnergy
public import CriticalQueryTrueResidualRootSizeMoment
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A C : Type*} [Fintype A] [Fintype C]

/-- A single forest edit may encounter up to four source endpoints.
The weighted footprint square is billed against source *rooted
second moments*, not a fourth-moment bound on components. -/
theorem forest_switch_squared_footprint
    (rate : A→ℝ) (hit : A→C→ℝ) (sz : C→ℝ) (foot : A→ℝ) (M J : ℝ)
    (hM : 0≤M)
    (hr : ∀ a,0≤rate a) (hHit : ∀ a c,0≤hit a c)
    (hf : ∀ a,0≤foot a)
    (hNum : ∀ a,∑ c,hit a c≤M)
    (hFoot : ∀ a,foot a≤∑ c,hit a c*sz c)
    (hLoad : ∀ c,∑ a,rate a*hit a c≤J*sz c) :
    ∑ a,rate a*foot a^2≤M*J*∑ c,(sz c)^3 := by
  have hCS (a : A) :
      (∑ c,hit a c*sz c)^2≤(∑ c,hit a c)*(∑ c,hit a c*(sz c)^2) := by
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _=>hHit a j)
      (fun j _=>mul_nonneg (hHit a j) (sq_nonneg _)) (fun j _=>le_of_eq (by ring))
  have hPt (a : A) : foot a^2≤M*(∑ c,hit a c*(sz c)^2) :=
    (pow_le_pow_left₀ (hf a) (hFoot a) 2).trans
      ((hCS a).trans
        (mul_le_mul_of_nonneg_right (hNum a) (sum_nonneg (fun j _=>mul_nonneg (hHit a j) (sq_nonneg _)))))
  calc
    _ ≤ ∑ a,rate a*(M*(∑ c,hit a c*(sz c)^2)) :=
      sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hPt a) (hr a))
    _ = M*(∑ a,∑ c,(rate a*hit a c)*(sz c)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [mul_left_comm (rate a) M, mul_sum]
      congr 1
      exact sum_congr rfl (fun c _=>by ring)
    _ = M*(∑ c,(∑ a,rate a*hit a c)*(sz c)^2) := by
      rw [sum_comm]
      congr 1
      exact sum_congr rfl (fun c _=>by rw [sum_mul])
    _ ≤ M*(∑ c,(J*sz c)*(sz c)^2) := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact sum_le_sum (fun c _=>mul_le_mul_of_nonneg_right (hLoad c) (sq_nonneg _))
    _ = _ := by
      rw [mul_assoc M J]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl (fun c _=>by ring)

/-- Cubes of component sizes sum to squared *rooted* sizes over vertices. -/
theorem forest_component_cubes_eq_root_square {V : Type*} [Fintype V] [DecidableEq C]
    (comp : V→C) :
    let sz := fun c=>((univ.filter (fun v=>comp v=c)).card:ℝ)
    (∑ c,(sz c)^3) = ∑ v,(sz (comp v))^2 := by
  classical
  let sz := fun c=>((univ.filter (fun v=>comp v=c)).card:ℝ)
  calc
    _ = ∑ c,∑ v ∈ (univ.filter (fun v=>comp v=c)),(sz (comp v))^2 := by
      apply sum_congr rfl
      intro c _
      have he : (∑ v ∈ (univ.filter (fun v=>comp v=c)),(sz (comp v))^2)=
          ∑ v ∈ (univ.filter (fun v=>comp v=c)),(sz c)^2 :=
        sum_congr rfl (fun v hv=>by rw [(mem_filter.mp hv).2])
      rw [he,sum_const,nsmul_eq_mul,pow_succ]
      change sz c^2*sz c=sz c*sz c^2
      ring
    _ = _ := sum_fiberwise_of_maps_to (fun v (_ : v∈(univ : Finset V))=>mem_univ (comp v)) _

/-- The incidence counts for insertion and exchange candidates use
ordered endpoints, an upper bound for either physical convention. -/
def forestPairHit {V : Type*} [DecidableEq C] (comp : V→C) (e : V×V) (c : C) : ℝ :=
  (if comp e.1=c then 1 else 0)+(if comp e.2=c then 1 else 0)

omit [Fintype C] in
theorem forest_pair_hit_load {V : Type*} [Fintype V] [DecidableEq C]
    (comp : V→C) (c : C) :
    ∑ e : V×V,forestPairHit comp e c =
      2*(Fintype.card V:ℝ)*((univ.filter (fun v=>comp v=c)).card:ℝ) := by
  have hC : (∑ v : V,if comp v=c then (1:ℝ) else 0)=((univ.filter (fun v=>comp v=c)).card:ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let I : V→ℝ := fun v=>if comp v=c then 1 else 0
  change (∑ e : V×V,(I e.1+I e.2))=_
  rw [Fintype.sum_prod_type]
  simp_rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  have hI : (∑ v,I v)=((univ.filter (fun v=>comp v=c)).card:ℝ) := hC
  rw [hI]
  ring

omit [Fintype C] in
theorem forest_exchange_hit_load {V : Type*} [Fintype V] [DecidableEq C]
    (comp : V→C) (c : C) :
    ∑ e : (V×V)×(V×V), (forestPairHit comp e.1 c+forestPairHit comp e.2 c) =
      4*(Fintype.card V:ℝ)^3*((univ.filter (fun v=>comp v=c)).card:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,
    forest_pair_hit_load,Fintype.card_prod,Nat.cast_mul]
  ring

omit [Fintype C] in
theorem forest_deletion_hit_load {V : Type*} [Fintype V] [DecidableEq C]
    (comp : V→C) (c : C) (D : Finset (V×V))
    (hSame : ∀ e∈D,comp e.1=comp e.2)
    (hSparse : (D.filter (fun e=>comp e.1=c)).card≤(univ.filter (fun v=>comp v=c)).card) :
    ∑ e∈D,forestPairHit comp e c≤2*((univ.filter (fun v=>comp v=c)).card:ℝ) := by
  have hEqual : (∑ e∈D,forestPairHit comp e c)=
      ∑ e∈D,if comp e.1=c then (2:ℝ) else 0 := by
    apply sum_congr rfl
    intro e he
    rw [forestPairHit,←hSame e he]
    split <;> norm_num
  rw [hEqual,←sum_filter,sum_const,nsmul_eq_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSparse) (by norm_num)

end
end JSP960.CriticalQuery.Predictable

