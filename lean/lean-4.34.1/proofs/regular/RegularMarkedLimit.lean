module

public import RegularMarkedMoment
@[expose] public section

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Marked

private theorem leading {d t : ℕ} {α : ℕ → Type} (S : (n : ℕ) → Finset (α n))
    (W : (n : ℕ) → α n → ℝ) (c a : ℝ)
    (card : ∀ᶠ n in admissible d, ((S n).card:ℝ) = fresh t n * c)
    (err : ℕ → ℝ) (decay : Tendsto err (admissible d) (𝓝 0))
    (h : ∀ᶠ n in admissible d, ∀ x ∈ S n, |(n:ℝ)^t * W n x - a| ≤ err n) :
    Tendsto (fun n => ∑ x ∈ S n, W n x) (admissible d) (𝓝 (c*a)) := by
  have top : admissible d ≤ atTop := inf_le_left
  have z := ((fresh_scale t).mono_left top).mul_const c
  rw [one_mul] at z
  have lo := z.mul ((tendsto_const_nhds (x:=a)).sub decay)
  have hi := z.mul ((tendsto_const_nhds (x:=a)).add decay)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have aux : ∀ᶠ n in admissible d,
      fresh t n / (n:ℝ)^t * c * (a-err n) ≤ ∑ x ∈ S n, W n x ∧
      (∑ x ∈ S n, W n x) ≤ fresh t n / (n:ℝ)^t * c * (a+err n) := by
    filter_upwards [card,h,(eventually_gt_atTop 0).filter_mono top] with n hc hx hn
    have pos : 0 < (n:ℝ)^t := by positivity
    have l (x) (h : x ∈ S n) : (a-err n)/(n:ℝ)^t ≤ W n x :=
      (div_le_iff₀' pos).mpr (by linarith only [(abs_le.mp (hx x h)).1])
    have u (x) (h : x ∈ S n) : W n x ≤ (a+err n)/(n:ℝ)^t :=
      (le_div_iff₀' pos).mpr (by linarith only [(abs_le.mp (hx x h)).2])
    have b := sum_le_sum l
    have e := sum_le_sum u
    rw [sum_const,nsmul_eq_mul,hc] at b e
    exact ⟨le_trans (le_of_eq (by ring)) b,le_trans e (le_of_eq (by ring))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (aux.mono fun _ v => v.1) (aux.mono fun _ v => v.2)

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {d : ℕ} (C : (n : ℕ) → Families I n d) (L : I → ℕ) (r : I → ℝ)
    (H : (n : ℕ) → Test I (Ω n) n d) (w : (n : ℕ) → Ω n → ℝ)

/-- The normalized contributions of bounded prescriptions. `a i` is the
one-cycle multiplier before the socket enumeration. -/
def Local (a : I → ℝ) : Prop :=
  ∀ k : I → ℕ, ∃ (B : ℝ) (err : ℕ → ℝ), 0 ≤ B ∧ Tendsto err (admissible d) (𝓝 0) ∧
    ∀ᶠ n in admissible d,
      (∀ A ∈ selections C k n, (n:ℝ)^(bundle A).card * mass (w n) (H n) A ≤ B) ∧
      (∀ A ∈ maximal (C n) L k,
        |(n:ℝ)^(totalSize L k) * mass (w n) (H n) A - ∏ i, (a i)^(k i)| ≤ err n)

theorem factorial (a : I → ℝ)
    (hl : ∀ i, 0 < L i)
    (hc : ∀ n i, ∀ P ∈ C n i, Circuit P ∧ P.card = L i)
    (count : ∀ n i (s : Finset (Fin n)),
      (((C n i).filter fun P => Disjoint (vertices P) s).card : ℝ) =
        fresh (L i) (n-s.card) * ((d:ℝ)^(L i) * r i))
    (hw : ∀ n ω, 0 ≤ w n ω) (unique : ∀ᶠ n in admissible d, Exclusive (C n) (H n))
    (hlocal : Local C L H w a) :
    FactorialLimits w (fun n => number (C n) (H n))
      (fun i => (d:ℝ)^(L i) * r i * a i) (admissible d) := by
  intro s v
  let k (i : I) := if i ∈ s then v i else 0
  let t := totalSize L k
  let M (n : ℕ) := maximal (C n) L k
  let W (n : ℕ) := mass (w n) (H n)
  have top : admissible d ≤ atTop := inf_le_left
  obtain ⟨B,err,hB,he,locality⟩ := hlocal k
  have card : ∀ᶠ n in admissible d, ((M n).card:ℝ) =
      fresh t n * ((d:ℝ)^t * ∏ i, factMean (r i) (k i)) := by
    filter_upwards [(eventually_ge_atTop t).filter_mono top] with n hn
    exact maximal_card _ L k r hl (fun i P h =>
      (hc n i P h).1.balanced.trans (hc n i P h).2) (count n) hn
  have lead := leading M W _ (∏ i, (a i)^(k i)) card err he (locality.mono fun _ u => u.2)
  let R (n : ℕ) := ∑ A ∈ selections C k n \ M n, W n A
  let K := ∑ j ∈ range t, (Fintype.card (Families I j d) : ℝ)*B
  have loss : Tendsto R (admissible d) (𝓝 0) := by
    have u := ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left top).const_mul K
    rw [mul_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun n => sum_nonneg fun _ _ => mass_pos (hw n) _ _) ?_
    filter_upwards [locality,unique,(eventually_gt_atTop t).filter_mono top] with n h hn ht
    change R n ≤ K * (n:ℝ)⁻¹
    rw [← div_eq_mul_inv]
    exact discarded (C n) L k (H n) (w n) (hc n)
      (hw n) hn hB h.1 ht
  have full := loss.add lead
  rw [zero_add] at full
  have heq (f : I → ℕ → ℝ) (hf : ∀ i, f i 0 = 1) :
      ∏ i, f i (k i) = ∏ i ∈ s, f i (v i) := by
    rw [← prod_subset (s₁:=s) (s₂:=univ) (f:=fun i => f i (k i))
      (subset_univ s) (fun i _ h => by simp [k,h,hf])]
    exact prod_congr rfl fun i hi => by simp [k,hi]
  have val : (d:ℝ)^t * (∏ i, factMean (r i) (k i)) * (∏ i, a i^k i) =
      ∏ i, factMean ((d:ℝ)^L i * r i * a i) (k i) := by
    unfold t totalSize
    rw [← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [factMean,factMean,mul_pow,mul_pow,pow_mul]
    ring
  rw [val,heq (fun i => factMean ((d:ℝ)^L i * r i * a i)) (by simp [factMean])] at full
  refine full.congr fun n => ?_
  have sub : M n ⊆ selections C k n := fun _ h => (mem_filter.mp h).1
  unfold R
  rw [sum_sdiff sub]
  refine (moment (C n) (H n) (w n) k).symm.trans ?_
  exact sum_congr rfl fun ω _ => congrArg (w n ω * ·)
    (heq (fun i j => ((number (C n) (H n) ω i).choose j : ℝ)) (by simp))

#print axioms factorial
end Response.Regular.PairingLimit.Marked
