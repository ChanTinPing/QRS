module

public import RegularPatterns
@[expose] public section

/-! From the combinatorics of compatible unions to mixed Poisson moments.
The disjoint term needs its leading count. Every non-leading class uses
at least one more pinned edge than free vertices. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


private theorem leading (d : ℕ) (hd : 0 < d) (t : ℕ) (c : ℝ) :
    Tendsto (fun n => fresh t n * c * prescribedMass d t n) atTop
      (𝓝 (c * (d:ℝ)⁻¹^t)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have aux (i : ℕ) : Tendsto (fun n : ℕ => ((n:ℝ)-i)*((d:ℝ)*n-(2*i+1))⁻¹)
      atTop (𝓝 (d:ℝ)⁻¹) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(i:ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [mul_zero,sub_zero] at h
    have hh := h.mul (pairing_scale hd' i)
    rw [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    field_simp
  have h := tendsto_finsetProd (f := fun (i : ℕ) (n : ℕ) =>
    ((n:ℝ)-i)*((d:ℝ)*n-(2*i+1))⁻¹) (range t) (fun i _ => aux i)
  simp only [prod_mul_distrib, prod_const, card_range] at h
  exact (h.const_mul c).congr fun n => by unfold fresh prescribedMass; ring

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (τ : (n : ℕ) → socket n d → socket n d)
    (C : (n : ℕ) → I → Finset (Pins (socket n d)))

def selections (k : I → ℕ) (n : ℕ) :=
  Fintype.piFinset (fun i => (C n i).powersetCard (k i))

def compatible (k : I → ℕ) (n : ℕ) :=
  (selections C k n).filter fun A => (endpoints (bundle A).toList).Nodup

def sizeClass {n : ℕ} (s : Finset (I → Finset (Pins (socket n d)))) (j : ℕ) :=
  s.filter fun A => (bundle A).card = j

omit [DecidableEq I] in
theorem cost_eq {n : ℕ} (A : I → Finset (Pins (socket n d))) :
    pinCost (bundle A) = if (endpoints (bundle A).toList).Nodup then
      prescribedMass d (bundle A).card n else 0 := by
  simp only [pinCost, prescribedMass, socket, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_comm (n:ℝ)]

private theorem cost_split {n : ℕ} (k : I → ℕ) (t : ℕ)
    (good : Finset (I → Finset (Pins (socket n d))))
    (sub : good ⊆ compatible C k n)
    (size : ∀ A ∈ good, (bundle A).card = t)
    (bad : ∀ A ∈ compatible C k n \ good, (bundle A).card ∈ Icc 1 t) :
    (∑ A ∈ selections C k n, pinCost (bundle A)) =
      good.card * prescribedMass d t n +
        ∑ j ∈ range t, ((sizeClass (compatible C k n \ good) (j+1)).card : ℝ) *
          prescribedMass d (j+1) n := by
  simp_rw [cost_eq]
  rw [← sum_filter]
  change (∑ A ∈ compatible C k n, _) = _
  rw [← sum_sdiff sub, add_comm]
  congr 1
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun A h => by rw [size A h]
  · have h (j : ℕ) : ((sizeClass (compatible C k n \ good) (j+1)).card : ℝ) *
          prescribedMass d (j+1) n =
        ∑ A ∈ compatible C k n \ good, if (bundle A).card = j+1 then
          prescribedMass d (j+1) n else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    simp_rw [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro A hA
    obtain ⟨hl,hu⟩ := mem_Icc.mp (bad A hA)
    rw [sum_eq_single ((bundle A).card-1)]
    · rw [Nat.sub_add_cancel hl, ite_eq_left rfl]
    · intro j _ hj
      exact ite_eq_right (by omega)
    · intro he
      exact (he (mem_range.mpr (by omega))).elim

/-- A fixed list of multiplicities can be handled by exact disjoint
enumeration and polynomial bounds on the remaining compatible unions. -/
theorem moment_limit (hd : 0 < d)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (ho : ∀ᶠ n in admissible d, oriented (bundle (C n)))
    (k : I → ℕ) (t : ℕ) (c : ℝ)
    (good : (n : ℕ) → Finset (I → Finset (Pins (socket n d))))
    (shape : ∀ᶠ n in admissible d, good n ⊆ compatible C k n ∧
      (∀ A ∈ good n, (bundle A).card = t) ∧
      (∀ A ∈ compatible C k n \ good n, (bundle A).card ∈ Icc 1 t))
    (count : ∀ᶠ n in admissible d, ((good n).card : ℝ) = fresh t n * c)
    (excess : ∀ j < t, ∃ K : ℝ, ∀ᶠ n in admissible d,
      ((sizeClass (compatible C k n \ good n) (j+1)).card : ℝ) ≤ K * (n:ℝ)^j) :
    Tendsto (fun n => ∑ σ : Config d n, (Fintype.card (Config d n) : ℝ)⁻¹ *
      ∏ i, ((occurrences (τ n) (C n) σ i).choose (k i) : ℝ)) (admissible d)
      (𝓝 (c * (d:ℝ)⁻¹^t)) := by
  have hl : admissible d ≤ atTop := inf_le_left
  let R (j n : ℕ) := ((sizeClass (compatible C k n \ good n) (j+1)).card : ℝ) *
    prescribedMass d (j+1) n
  have hR (j : ℕ) (hj : j ∈ range t) :
      Tendsto (R j) (admissible d) (𝓝 0) := by
    obtain ⟨K,hK⟩ := excess j (mem_range.mp hj)
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hu := ((overlap_limit hd' (Nat.lt_succ_self j)).mono_left hl).const_mul K
    rw [mul_zero] at hu
    have hpos : ∀ᶠ n in admissible d, 0 ≤ prescribedMass d (j+1) n := by
      filter_upwards [(eventually_gt_atTop (2*j+1)).filter_mono hl] with n hn
      refine prod_nonneg fun i hi => inv_nonneg.mpr (sub_nonneg.mpr ?_)
      have h : 2*i+1 ≤ d*n := by
        have h₀ : n ≤ d*n := Nat.le_mul_of_pos_left _ hd
        have : i < j+1 := mem_range.mp hi
        change 2*j+1 < n at hn
        omega
      exact_mod_cast h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact hpos.mono fun _ h => mul_nonneg (Nat.cast_nonneg _) h
    filter_upwards [hK,hpos] with n h hn
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hn
  have hs := tendsto_finsetSum (range t) hR
  simp only [sum_const_zero] at hs
  have h := ((leading d hd t c).mono_left hl).add hs
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [pairs,ho,shape,count] with n hn hor hsh hc
  rw [moment (τ n) hn.1 hn.2 (C n) hor k,
    show (∑ A ∈ Fintype.piFinset (fun i => (C n i).powersetCard (k i)), pinCost (bundle A)) =
      _ from cost_split C k t (good n) hsh.1 hsh.2.1 hsh.2.2, hc]

/-- The remaining hypotheses concern finite enumerations. There are no
moment limits or independence hypotheses on the graph counts here. -/
theorem factorial_of_counts (hd : 0 < d)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (ho : ∀ᶠ n in admissible d, oriented (bundle (C n))) (r : I → ℝ)
    (counts : ∀ k : I → ℕ, ∃ (t : ℕ) (good : (n : ℕ) → Finset (I → Finset (Pins (socket n d)))),
      (∀ᶠ n in admissible d, good n ⊆ compatible C k n ∧
        (∀ A ∈ good n, (bundle A).card = t) ∧
        (∀ A ∈ compatible C k n \ good n, (bundle A).card ∈ Icc 1 t)) ∧
      (∀ᶠ n in admissible d, ((good n).card : ℝ) =
        fresh t n * ((d:ℝ)^t * ∏ i, factMean (r i) (k i))) ∧
      (∀ j < t, ∃ K : ℝ, ∀ᶠ n in admissible d,
        ((sizeClass (compatible C k n \ good n) (j+1)).card : ℝ) ≤ K * (n:ℝ)^j)) :
    FactorialLimits (fun n (_ : Config d n) => (Fintype.card (Config d n) : ℝ)⁻¹)
      (fun n σ => occurrences (τ n) (C n) σ) r (admissible d) := by
  intro s k
  let m (i : I) := if i ∈ s then k i else 0
  obtain ⟨t,good,hg,hc,hb⟩ := counts m
  have h := moment_limit τ C hd pairs ho m t _ good hg hc hb
  have ht : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [inv_pow, mul_comm ((d:ℝ)^t), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), mul_one] at h
  have he (f : I → ℕ → ℝ) (hf : ∀ i, f i 0 = 1) :
      ∏ i, f i (m i) = ∏ i ∈ s, f i (k i) := by
    rw [← prod_subset (s₁ := s) (s₂ := univ) (f := fun i => f i (m i))
      (subset_univ s) (fun i _ hi => by simp [m,hi,hf])]
    exact prod_congr rfl fun i hi => by simp [m,hi]
  rw [he (fun i => factMean (r i)) (by simp [factMean])] at h
  refine h.congr fun n => sum_congr rfl fun σ _ => ?_
  rw [he (fun i j => ((occurrences (τ n) (C n) σ i).choose j : ℝ)) (by simp)]

#print axioms factorial_of_counts
#print axioms moment_limit
end Response.Regular.PairingLimit
