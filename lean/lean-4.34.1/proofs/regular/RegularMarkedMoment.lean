module

public import RegularMarkedShape
@[expose] public section

/-! Expand mixed binomial moments under a weighted law. The local tests
may distinguish mutually exclusive marks of the same length. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Marked

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] {d n : ℕ}

abbrev Test (I Ω : Type) (n d : ℕ) := Ω → I → Pins (socket n d) → Prop

def number (C : Families I n d) (H : Test I Ω n d) (ω : Ω) (i : I) :=
  ((C i).filter (H ω i)).card

def mass (w : Ω → ℝ) (H : Test I Ω n d) (A : Families I n d) :=
  ∑ ω, if ∀ i, ∀ P ∈ A i, H ω i P then w ω else 0

def Exclusive (C : Families I n d) (H : Test I Ω n d) : Prop :=
  ∀ ω i j P, P ∈ C i → P ∈ C j → H ω i P → H ω j P → i = j

omit [Fintype I] [DecidableEq I] [Fintype Ω] in
private theorem choose_count (C : Families I n d) (H : Test I Ω n d)
    (ω : Ω) (i : I) (k : ℕ) :
    ((number C H ω i).choose k : ℝ) =
    ∑ A ∈ (C i).powersetCard k, if ∀ P ∈ A, H ω i P then (1:ℝ) else 0 := by
  have he : ((C i).filter (H ω i)).powersetCard k =
      ((C i).powersetCard k).filter (fun A => ∀ P ∈ A, H ω i P) := by
    ext A
    simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨ha,hk⟩
      exact ⟨⟨fun _ h => (mem_filter.mp (ha h)).1,hk⟩,fun _ h => (mem_filter.mp (ha h)).2⟩
    · rintro ⟨⟨ha,hk⟩,hf⟩
      exact ⟨fun P h => mem_filter.mpr ⟨ha h,hf P h⟩,hk⟩
  rw [← sum_filter,← he,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
  rfl

theorem moment (C : Families I n d) (H : Test I Ω n d) (w : Ω → ℝ) (k : I → ℕ) :
    (∑ ω, w ω * ∏ i, ((number C H ω i).choose (k i) : ℝ)) =
    ∑ A ∈ Fintype.piFinset (fun i => (C i).powersetCard (k i)), mass w H A := by
  have prod (ω : Ω) (A : Families I n d) :
      (∏ i, if ∀ P ∈ A i, H ω i P then (1:ℝ) else 0) =
        if ∀ i, ∀ P ∈ A i, H ω i P then 1 else 0 := by
    split
    next h => exact prod_eq_one fun i _ => ite_eq_left (h i)
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [choose_count,prod_univ_sum,prod,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  rfl

omit [DecidableEq I] in
theorem mass_pos {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (H : Test I Ω n d)
    (A : Families I n d) : 0 ≤ mass w H A :=
  sum_nonneg fun ω _ => by split <;> simp [hw]

theorem live_excess {C A : Families I n d} {L k : I → ℕ} {H : Test I Ω n d}
    {w : Ω → ℝ} (unique : Exclusive C H)
    (hc : ∀ i, ∀ P ∈ C i, Circuit P ∧ P.card = L i)
    (hs : A ∈ Fintype.piFinset (fun i => (C i).powersetCard (k i)))
    (hn : A ∉ maximal C L k) (hm : mass w H A ≠ 0) :
    (vertices (bundle A)).card < (bundle A).card ∧ (bundle A).card ≤ totalSize L k := by
  refine excess hc hs hn ?_
  intro i j P hi hj
  by_contra hij
  refine hm (sum_eq_zero fun ω _ => ite_eq_right fun h => ?_)
  exact hij (unique ω i j P ((mem_powersetCard.mp (Fintype.mem_piFinset.mp hs i)).1 hi)
    ((mem_powersetCard.mp (Fintype.mem_piFinset.mp hs j)).1 hj) (h i P hi) (h j P hj))

theorem fresh_scale (t : ℕ) :
    Tendsto (fun n : ℕ => fresh t n / (n:ℝ)^t) atTop (𝓝 1) := by
  have h (i : ℕ) : Tendsto (fun n : ℕ => ((n:ℝ)-i)/n) atTop (𝓝 1) := by
    have e := (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (i:ℝ))
    rw [mul_zero,sub_zero] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,← div_eq_mul_inv,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  have e := tendsto_finsetProd (f:=fun (i n : ℕ) => ((n:ℝ)-i)/n) (range t) (fun i _ => h i)
  simpa only [prod_div_distrib,prod_const,one_pow,card_range,fresh] using e

/-- Non-maximal selections cost at most one inverse power of the size.
No local convergence is needed on these selections. -/
theorem discarded (C : Families I n d) (L k : I → ℕ) (H : Test I Ω n d) (w : Ω → ℝ)
    (hc : ∀ i, ∀ P ∈ C i, Circuit P ∧ P.card = L i)
    (hw : ∀ ω, 0 ≤ w ω) (unique : Exclusive C H)
    {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ A ∈ Fintype.piFinset (fun i => (C i).powersetCard (k i)),
      (n:ℝ)^(bundle A).card * mass w H A ≤ B)
    (hn : totalSize L k < n) :
    (∑ A ∈ Fintype.piFinset (fun i => (C i).powersetCard (k i)) \ maximal C L k,
       mass w H A) ≤
    (∑ j ∈ range (totalSize L k), (Fintype.card (Families I j d) : ℝ)*B) / n := by
  let S := Fintype.piFinset (fun i => (C i).powersetCard (k i)) \ maximal C L k
  let T (j : ℕ) := S.filter fun A => (bundle A).card = j+1 ∧ mass w H A ≠ 0
  have big (A) (hA : A ∈ S) (hm : mass w H A ≠ 0) :=
    live_excess unique hc (mem_sdiff.mp hA).1 (mem_sdiff.mp hA).2 hm
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  calc
    (∑ A ∈ S, mass w H A) ≤ ∑ j ∈ range (totalSize L k), ∑ A ∈ T j, mass w H A := by
      unfold T
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun A ha => ?_
      by_cases h : mass w H A = 0
      · simp [h]
      obtain ⟨a,b⟩ := big A ha h
      refine le_trans ?_ (single_le_sum (f:=fun j => if (bundle A).card = j+1 ∧ mass w H A ≠ 0
        then mass w H A else 0) (fun _ _ => by split <;> simp [mass_pos hw])
          (mem_range.mpr (show (bundle A).card-1 < totalSize L k by omega)))
      rw [ite_eq_left ⟨by omega,h⟩]
    _ ≤ _ := by
      rw [div_eq_mul_inv,Finset.sum_mul]
      refine sum_le_sum fun j hj => ?_
      have count := support_bound (T j) ((mem_range.mp hj).trans hn).le (fun A hA => by
        obtain ⟨ha,eq,hm⟩ := mem_filter.mp hA
        have := (big A ha hm).1
        omega)
      have each (A) (hA : A ∈ T j) : mass w H A ≤ B / (n:ℝ)^(j+1) := by
        obtain ⟨ha,eq,_⟩ := mem_filter.mp hA
        rw [le_div_iff₀' (by positivity),← eq]
        exact bound A (mem_sdiff.mp ha).1
      refine (sum_le_sum each).trans ?_
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ B/(n:ℝ)^(j+1))).trans_eq ?_
      rw [pow_succ]
      field_simp

end Response.Regular.PairingLimit.Marked
