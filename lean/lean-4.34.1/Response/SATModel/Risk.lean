module

public import Response.SATModel.Exchange
@[expose] public section

/-!
Risk of a shortened clause. `hazard X U` is the one-step probability of
destroying a currently nonempty family. Filtering by one independent short
list first lets us pay a third power by an exact sum of ordinary hazards.
All clock lengths are finite integers. The slope 8 in the horizon is only a
convenient upper bound for the densities of interest.
-/
noncomputable section
namespace Response.SATModel.Walk
open Finset
open scoped BigOperators
variable {A I : Type} [Fintype I] [Nonempty I]

def hazard (X : I → Set A) (U : Set A) := run X 1 dead U - dead U

/-- Tangent bound for a short test, valid also for repeated occurrences
of the distinguished name. -/
def Short (n : ℕ) (X Y : I → Set A) : Prop :=
  ∀ (U : Set A) (z : ℝ), 0 ≤ z → z ≤ 1 →
    n * z * hazard Y U ≤ 9 * (hazard X U + z^3 + 1/n)

/-- A reserve of one covers all repeated-name terms. -/
def reserve (X Y : I → Set A) (M : ℕ) (U : Set A) :=
  (∑ j ∈ range M, run Y j (hazard X) U) + 1

variable {X Y Z : I → Set A} {n M : ℕ}

theorem hazard_nonneg (X : I → Set A) (U : Set A) : 0 ≤ hazard X U :=
  sub_nonneg.mpr (dead_step X 0 U)

theorem reserve_pos (X Y : I → Set A) (M : ℕ) (U : Set A) :
    0 < reserve X Y M U :=
  add_pos_of_nonneg_of_pos
    (sum_nonneg fun _ _ => run_nonneg Y _ _ (hazard_nonneg X)) one_pos

theorem reserve_total (X Y : I → Set A) (M k : ℕ) (U : Set A) :
    ∑ i ∈ range k, run X i (reserve X Y M) U ≤ (M:ℝ) + k := by
  have h (j : ℕ) : ∑ i ∈ range k, run X i (run Y j (hazard X)) U ≤ 1 := by
    simp only [run_commute X Y, ← run_sum]
    have hh : (fun V => ∑ i ∈ range k, run X i (hazard X) V) =
        (fun V => run X k dead V - dead V) := funext (hazard_telescope X k)
    rw [hh]
    exact (run_mono Y j (g := fun _ => 1)
      (fun V _ => (sub_le_self _ (dead_mem V).1).trans (run_unit X k dead_mem V).2)).trans_eq
      (run_const _ _ _ _)
  unfold reserve
  simp only [run_add, run_const, run_sum, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  rw [sum_comm]
  simpa using sum_le_sum (s := range M) (fun j _ => h j)

theorem Short.charge (hs : Short n X Y) (hn : 0 < n) (hM : M ≤ 8*n)
    {U : Set A} (hU : U.Nonempty) :
    n * run Y M dead U * √(run Y M dead U) ≤ 4096 * reserve X Y M U := by
  let q := run Y M dead U
  let z := √q / 16
  have hq : q ∈ Set.Icc (0:ℝ) 1 := run_unit _ _ dead_mem _
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := by
    have hh := Real.sq_sqrt hq.1
    unfold z
    nlinarith [hq.2]
  have step (j : ℕ) : n * z * run Y j (hazard Y) U ≤
      9 * (run Y j (hazard X) U + z^3 + 1/n) := by
    have h := run_mono Y j (U := U) (f := fun V => n * z * hazard Y V)
      (g := fun V => 9 * (hazard X V + z^3 + 1/n)) (fun V _ => hs V z hz hz')
    simpa only [run_mul,run_add,run_const] using h
  have ht := sum_le_sum (s := range M) (fun j _ => step j)
  have he : ∑ j ∈ range M, run Y j (hazard Y) U = q := by
    change (∑ j ∈ range M, run Y j (fun V => run Y 1 dead V - dead V) U) = _
    rw [hazard_telescope,dead_eq hU,sub_zero]
  rw [← mul_sum, he, ← mul_sum, sum_add_distrib, sum_add_distrib] at ht
  simp only [sum_const, card_range, nsmul_eq_mul] at ht
  have hmr : (M:ℝ) ≤ 8*n := by exact_mod_cast hM
  have hm1 : (M:ℝ) * (1/n) ≤ 8 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr hmr
  have hm3 := mul_le_mul_of_nonneg_right hmr (pow_nonneg hz 3)
  have he' : z^3 = q * z / 256 := by
    unfold z
    have h := Real.sq_sqrt hq.1
    calc
      _ = (√q)^2 * (√q/16) / 256 := by ring
      _ = _ := by rw [h]
  rw [he'] at hm3 ht
  have hsum := sum_nonneg (s := range M) (fun j _ => run_nonneg Y j U (hazard_nonneg X))
  change (n:ℝ) * q * √q ≤ 4096 * ((∑ j ∈ range M, run Y j (hazard X) U)+1)
  unfold z at ht hm3
  linarith only [ht,hm1,hm3,hsum]

theorem Short.lifetime (hs : Short n X Y) (hn : 0 < n) (hM : M ≤ 8*n)
    (u : ℕ) (U : Set A) :
    u * (n * run Y M dead U * √(run Y M dead U) * run X u live U) ≤
      4096 * ((M:ℝ) + u) := by
  let q := run Y M dead U
  have hq : 0 ≤ q := (run_unit Y M dead_mem U).1
  let a := n * q * √q
  have ha : 0 ≤ a := by unfold a; positivity
  have h (V : Set A) (hv : V ⊆ U) :
      a * live V ≤ 4096 * reserve X Y M V := by
    rcases Set.eq_empty_or_nonempty V with he|he
    · rw [he,live_empty,mul_zero]
      exact mul_nonneg (by norm_num) (reserve_pos _ _ _ _).le
    rw [live_eq he,mul_one]
    have hle : q ≤ run Y M dead V := run_antitone Y M dead_antitone hv
    refine le_trans ?_ (hs.charge hn hM he)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)) (Real.sqrt_le_sqrt hle)
      (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (run_unit Y M dead_mem V).1)
  have step (i : ℕ) (hi : i ∈ range u) :
      a * run X u live U ≤ 4096 * run X i (reserve X Y M) U := by
    refine (mul_le_mul_of_nonneg_left (live_antitone X U (mem_range.mp hi).le) ha).trans ?_
    simpa only [run_mul] using (run_mono X i (f := fun V => a * live V)
      (g := fun V => 4096 * reserve X Y M V) h)
  have hh := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (reserve_total X Y M u U) (by norm_num))

private theorem scale_bound {q s n t h : ℝ} (hq : 0 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (ht : 0 ≤ t) (hc : n*q*√q ≤ 4096*h)
    (hl : t^3 * (n*q*√q*s) ≤ 4096 * (16*n)) :
    n * t * (s*q*q) ≤ 268435456*h := by
  have hy : t * √q * s ≤ 65536 := by
    rcases le_total (t * √q) 1 with h|h
    · exact (mul_le_of_le_one_right (by positivity) hs.2).trans (h.trans (by norm_num))
    have hcub : (t * √q)^3 * s ≤ 65536 := by
      have he : t^3 * (n*q*√q*s) = n * ((t*√q)^3*s) := by
        rw [mul_pow, pow_succ (√q) 2, Real.sq_sqrt hq]
        ring
      apply le_of_mul_le_mul_left _ hn
      linarith only [hl,he]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ h (by decide : 3 ≠ 0)) hs.1).trans hcub
  calc
    _ = (n*q*√q) * (t*√q*s) := by
      rw [show (n*q*√q) * (t*√q*s) = (√q)^2 * (n*t*s*q) from by ring, Real.sq_sqrt hq]
      ring
    _ ≤ (4096*h) * 65536 := by
      exact mul_le_mul hc hy (mul_nonneg (by positivity) hs.1) (by linarith [show 0 ≤ n*q*√q by positivity])
    _ = _ := by ring

theorem Short.two_cost (hs : Short n X Y) (hn : 0 < n) (hM : M ≤ 8*n)
    {t : ℕ} (ht : t^3 ≤ 8*n) (U : Set A) :
    n * t * (run X (t^3) live U * run Y M dead U * run Y M dead U) ≤
      268435456 * reserve X Y M U := by
  rcases Set.eq_empty_or_nonempty U with hU|hU
  · rw [hU,run_empty,live_empty,zero_mul,zero_mul,mul_zero]
    exact mul_nonneg (by norm_num) (reserve_pos _ _ _ _).le
  have h := hs.lifetime hn hM (t^3) U
  rw [Nat.cast_pow] at h
  refine scale_bound (run_unit _ _ dead_mem _).1 (run_unit _ _ live_mem _)
    (by exact_mod_cast hn) (Nat.cast_nonneg _) (hs.charge hn hM hU) (h.trans ?_)
  gcongr
  have hm : (M:ℝ) ≤ 8*n := by exact_mod_cast hM
  have ht' : (t:ℝ)^3 ≤ 8*n := by exact_mod_cast ht
  linarith

/-- A delay of `t^3` tests gives an integrated double-failure price of order
`1/t`, with no time union bound. -/
theorem two_extensions (hs : Separated X Y Z) (hy : Short n X Y) (hz : Short n X Z)
    (hn : 0 < n) (hM : M ≤ 8*n) {t : ℕ} (ht : t^3 ≤ 8*n) (U : Set A) :
    t * (∑ k ∈ range (M+1), joint X Y Z (run X (t^3) live) k U Set.univ Set.univ)
      ≤ 10000000000 := by
  let f := run X (t^3) live
  have hf : 0 ≤ f := fun V => (run_unit X (t^3) live_mem V).1
  have hstep (V : Set A) :
      n * (t:ℝ) * price Y Z f M V Set.univ Set.univ ≤
      268435456 * (reserve X Y M V + reserve X Z M V) := by
    have hq := sq_nonneg (run Y M dead V - run Z M dead V)
    have aux := mul_nonneg (show 0 ≤ (n:ℝ) * t * f V from
      mul_nonneg (by positivity) (hf V)) hq
    have hy' := hy.two_cost hn hM ht V
    have hz' := hz.two_cost hn hM ht V
    have hr := reserve_pos X Y M V
    have hs' := reserve_pos X Z M V
    simp only [price, Set.inter_univ, f] at aux ⊢
    linarith only [aux,hy',hz',hr,hs']
  have hb (k : ℕ) :
      n * (t:ℝ) * bill X Y Z f M k U Set.univ Set.univ ≤
        268435456 * (run X k (reserve X Y M) U + run X k (reserve X Z M) U) := by
    simpa only [run_mul,run_add,bill] using
      (run_mono X k (U := U) (f := fun V => n * (t:ℝ) * price Y Z f M V Set.univ Set.univ)
        (g := fun V => 268435456 * (reserve X Y M V + reserve X Z M V)) (fun V _ => hstep V))
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0:ℝ) < n)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (clock_exchange X Y Z f hs hf M U Set.univ Set.univ)
    (by positivity : 0 ≤ n * (t:ℝ))).trans ?_
  have hsum := sum_le_sum (s := range (M+1)) (fun k _ => hb k)
  rw [← mul_sum,← mul_sum,sum_add_distrib] at hsum
  refine hsum.trans ?_
  have ht1 := reserve_total X Y M (M+1) U
  have ht2 := reserve_total X Z M (M+1) U
  have hm : (M:ℝ) ≤ 8*n := by exact_mod_cast hM
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_succ] at ht1 ht2
  linarith only [hm,h1,ht1,ht2]

end Response.SATModel.Walk

#print axioms Response.SATModel.Walk.two_extensions
