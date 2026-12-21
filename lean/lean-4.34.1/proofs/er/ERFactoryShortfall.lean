module

public import Response.ERLower.PublicFactory
public import Response.ERLower.ProductVariance
@[expose] public section

/-!
# Degree shortfalls of a packed ER source factory

The physical word has one slot for each slot of each macro. A legal
packing injects all occupied macro vertices into the host. This preserves
their positive degrees even when the number of isolates varies. We bound
the expected shortfall under the original independent macro law and pay
for failed packings without conditioning that law.
-/

noncomputable section
namespace Response.ERLower
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology

variable {I X V : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V]
variable {n m b : ℕ}

omit [Fintype V] in
theorem pairDegree_pos_at (word : PairWord V b) (j : Slots b) :
    0 < pairDegree word (word j) := by
  unfold pairDegree
  rw [hist_sum]
  have h : (if word j = word j then (1 : ℕ) else 0) ≤
      ∑ k, if word k = word j then (1 : ℕ) else 0 :=
    single_le_sum (f := fun k : Slots b => if word k = word j then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h' : 1 ≤ ∑ k, if word k = word j then (1 : ℕ) else 0 := by simpa using h
  exact h'

/-- Every occupied macro vertex receives a distinct host name and every
actual endpoint slot retains its macro's vertex through that naming. -/
structure FactoryPacking (block : I → PairWord V b) (word : PairWord (Fin n) m) where
  slots : I × Slots b ≃ Slots m
  names : (Σ i, {v : V // 0 < pairDegree (block i) v}) ↪ Fin n
  endpoint : ∀ i j, word (slots (i,j)) =
    names ⟨i, ⟨block i j, pairDegree_pos_at (block i) j⟩⟩

namespace FactoryPacking
variable {block : I → PairWord V b} {word : PairWord (Fin n) m}

omit [DecidableEq I] [Fintype V] in
/-- This exact count uses all the physical slots of the supplied word. -/
theorem degree_eq (P : FactoryPacking block word)
    (i : I) (v : {v : V // 0 < pairDegree (block i) v}) :
    pairDegree word (P.names ⟨i, v⟩) = pairDegree (block i) v := by
  change histogram word (P.names ⟨i, v⟩) = histogram (block i) v
  simp only [hist_sum]
  rw [← Equiv.sum_comp P.slots, Fintype.sum_prod_type, sum_eq_single i]
  · apply sum_congr rfl
    intro j _
    rw [P.endpoint]
    have he : P.names ⟨i, ⟨block i j, pairDegree_pos_at (block i) j⟩⟩ =
        P.names ⟨i, v⟩ ↔ block i j = v.val := by
      constructor
      · intro h
        exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp (P.names.injective h)).2)
      · intro h
        exact congrArg (fun z => P.names ⟨i,z⟩) (Subtype.ext h)
    by_cases h : block i j = v.val
    · rw [ite_eq_left (he.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt he.mp h), ite_eq_right h]
  · intro l _ hl
    apply sum_eq_zero
    intro j _
    rw [P.endpoint, ite_eq_right]
    intro h
    exact hl (congrArg Sigma.fst (P.names.injective h))
  · simp

omit [DecidableEq I] in
/-- The source degree class includes the disjoint union of the positive
degree classes of the macros. -/
theorem count_le (P : FactoryPacking block word) {a : ℕ} (ha : 0 < a) :
    (∑ i, histogram (pairDegree (block i)) a) ≤ histogram (pairDegree word) a := by
  let g (v : Σ i, {v : V // pairDegree (block i) v = a}) :
      {x : Fin n // pairDegree word x = a} :=
    let active : {x : V // 0 < pairDegree (block v.1) x} :=
      ⟨v.2, by rw [v.2.property]; exact ha⟩
    ⟨P.names ⟨v.1, active⟩, (P.degree_eq v.1 active).trans v.2.property⟩
  have hg : Function.Injective g := by
    rintro ⟨i, v⟩ ⟨j, u⟩ h
    have he := P.names.injective (congrArg Subtype.val h)
    have hij : i = j := congrArg Sigma.fst he
    have hv : v.val = u.val := congrArg (fun z : Σ i, {x : V // 0 < pairDegree (block i) x} =>
      z.2.val) he
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hv)
  simpa only [Fintype.card_sigma, histogram] using Fintype.card_le_of_injective g hg

end FactoryPacking

/-- Number of occupied vertices in a macro. Isolates consume no socket. -/
def factoryActive (word : PairWord V b) : ℕ :=
  Fintype.card {v : V // 0 < pairDegree word v}

private def namesOfCapacity (blocks : I → PairWord V b) (h : (∑ i, factoryActive (blocks i)) ≤ n) :
    (Σ i, {v : V // 0 < pairDegree (blocks i) v}) ↪ Fin n :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_sigma, Fintype.card_fin, factoryActive] using h))

/-- Assemble the endpoint word whenever the occupied vertices fit in the
host. The overfull case may use any word, since the budget pays that event. -/
def packedFactoryWord [NeZero n] (slots : I × Slots b ≃ Slots m) (blocks : I → PairWord V b) :
    PairWord (Fin n) m :=
  if h : (∑ i, factoryActive (blocks i)) ≤ n then
    fun r =>
      let s := slots.symm r
      namesOfCapacity blocks h ⟨s.1, ⟨blocks s.1 s.2, pairDegree_pos_at (blocks s.1) s.2⟩⟩
  else fun _ => 0

omit [DecidableEq I] in
theorem packedFactoryWord_fits [NeZero n] (slots : I × Slots b ≃ Slots m)
    (blocks : I → PairWord V b) (h : (∑ i, factoryActive (blocks i)) ≤ n) :
    Nonempty (FactoryPacking blocks (packedFactoryWord (n := n) slots blocks)) := by
  refine ⟨⟨slots, namesOfCapacity blocks h, fun i j => ?_⟩⟩
  rw [packedFactoryWord, dite_eq_left h]
  exact congrArg
    (fun s : I × Slots b =>
      namesOfCapacity blocks h ⟨s.1, ⟨blocks s.1 s.2, pairDegree_pos_at (blocks s.1) s.2⟩⟩)
    (slots.symm_apply_apply (i,j))

/-- Degree-class count of a single macro, measured before its host name
is chosen. -/
def factoryDegree (blocks : I → X → PairWord V b) (a : ℕ) (i : I) (x : X) : ℝ :=
  histogram (pairDegree (blocks i x)) a

/-- Expected aggregate degree frequency of the independent macro input. -/
def factoryMean (q : I → Probe.Law X) (blocks : I → X → PairWord V b)
    (n a : ℕ) : ℝ :=
  (∑ i, avg (q i) (factoryDegree blocks a i)) / n

/-- Geometric failure event in the original product law. -/
def factoryBad (blocks : I → X → PairWord V b) (w : (I → X) → PairWord (Fin n) m)
    (z : I → X) : ℝ :=
  if Nonempty (FactoryPacking (fun i => blocks i (z i)) (w z)) then 0 else 1

private theorem avg_factory_count (q : I → Probe.Law X)
    (f : I → X → ℝ) :
    avg (tensor q) (fun z => ∑ i, f i (z i)) = ∑ i, avg (q i) (f i) := by
  rw [avg_finset_sum']
  apply sum_congr rfl
  intro i _
  rw [tensor_refresh q i]
  simp only [Function.update_self, avg_const]

private theorem factory_count_variance (q : I → Probe.Law X) (f : I → X → ℝ)
    {C : ℝ} (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ C) :
    finiteVar (tensor q) (fun z => ∑ i, f i (z i)) ≤
      (Fintype.card I : ℝ) * C^2 / 2 := by
  let F (z : I → X) := ∑ i, f i (z i)
  have hd (i : I) (z : I → X) (x : X) :
      F z - F (Function.update z i x) = f i (z i) - f i x := by
    unfold F
    rw [← sum_erase_add (s := univ) (f := fun j => f j (z j)) (mem_univ i),
      ← sum_erase_add (s := univ) (f := fun j => f j (Function.update z i x j)) (mem_univ i),
      Function.update_self]
    have he : (∑ j ∈ univ.erase i, f j (Function.update z i x j)) =
        ∑ j ∈ univ.erase i, f j (z j) :=
      sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
    rw [he]
    ring
  have he (i : I) : effectAt q i F ≤ C^2 := by
    have hpt (z : I → X) (x : X) : (F z - F (Function.update z i x))^2 ≤ C^2 := by
      rw [hd, ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hf i (z i)).1, (hf i x).2],
        by linarith [(hf i x).1, (hf i (z i)).2]⟩
    simpa only [effectAt, avg_const] using Probe.mono (tensor q) (fun z => Probe.mono (q i) (hpt z))
  have hv := variance_tensor q univ F (fun z z' h => congrArg F (funext fun i => h i (mem_univ i)))
  refine hv.trans (div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 2))
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => he i)

/-- The expected packing failure is controlled by the occupied-vertex
variance divided by the square of the spare host size. -/
theorem factory_bad_of_margin (q : I → Probe.Law X)
    (blocks : I → X → PairWord V b) (w : (I → X) → PairWord (Fin n) m)
    (hpack : ∀ z, (∑ i, factoryActive (blocks i (z i))) ≤ n →
      Nonempty (FactoryPacking (fun i => blocks i (z i)) (w z)))
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : (∑ i, avg (q i) (fun x => (factoryActive (blocks i x) : ℝ))) + δ ≤ n) :
    avg (tensor q) (factoryBad blocks w) ≤
      ((Fintype.card I : ℝ) * (Fintype.card V : ℝ)^2 / 2) / δ^2 := by
  let f (i : I) (x : X) : ℝ := factoryActive (blocks i x)
  let F (z : I → X) := ∑ i, f i (z i)
  let L := ∑ i, avg (q i) (f i)
  have hmean : avg (tensor q) F = L := avg_factory_count q f
  have hcard (i : I) (x : X) : 0 ≤ f i x ∧ f i x ≤ (Fintype.card V : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    unfold f factoryActive
    exact_mod_cast Fintype.card_subtype_le (fun v => 0 < pairDegree (blocks i x) v)
  have hV := factory_count_variance q f hcard
  change finiteVar (tensor q) F ≤ _ at hV
  rw [finiteVar_centered, hmean] at hV
  have hb (z : I → X) : δ^2 * factoryBad blocks w z ≤ (F z - L)^2 := by
    unfold factoryBad
    by_cases h : Nonempty (FactoryPacking (fun i => blocks i (z i)) (w z))
    · rw [ite_eq_left h, mul_zero]
      exact sq_nonneg _
    · have hsize : (n : ℝ) < F z := by
        by_contra! hz
        apply h (hpack z ?_)
        unfold F f at hz
        exact_mod_cast hz
      rw [ite_eq_right h, mul_one]
      have hgap' : L + δ ≤ (n : ℝ) := hgap
      exact pow_le_pow_left₀ hδ.le (by linarith only [hgap', hsize]) 2
  have h := (Probe.mono (tensor q) hb).trans hV
  rw [Probe.scale] at h
  exact (le_div_iff₀ (pow_pos hδ 2)).mpr (by simpa only [mul_comm] using h)

/-- The expected physical degree shortfall is bounded by the macro bias, the
product-law fluctuation and the probability that the naming fails. -/
theorem source_shortfall_bound (q : I → Probe.Law X)
    (blocks : I → X → PairWord V b) (w : (I → X) → PairWord (Fin n) m)
    {p : ℕ → ℝ} {a : ℕ} (ha : 0 < a) (hp : 0 ≤ p a) (hn : 0 < n) :
    avg (tensor q) (fun z => degreeShort p (w z) a) ≤
      |p a - factoryMean q blocks n a| +
        √((Fintype.card I : ℝ) * (Fintype.card V : ℝ)^2 / 2) / n +
        p a * avg (tensor q) (factoryBad blocks w) := by
  let F (z : I → X) := ∑ i, factoryDegree blocks a i (z i)
  let L := ∑ i, avg (q i) (factoryDegree blocks a i)
  have hmean : avg (tensor q) F = L := avg_factory_count q _
  have hcard (i : I) (x : X) : 0 ≤ factoryDegree blocks a i x ∧
      factoryDegree blocks a i x ≤ (Fintype.card V : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    unfold factoryDegree histogram
    exact_mod_cast Fintype.card_subtype_le (fun v => pairDegree (blocks i x) v = a)
  have hC := factory_count_variance q (factoryDegree blocks a) hcard
  change finiteVar (tensor q) F ≤ _ at hC
  rw [finiteVar_centered, hmean] at hC
  have habs : avg (tensor q) (fun z => |F z - L|) ≤
      √((Fintype.card I : ℝ) * (Fintype.card V : ℝ)^2 / 2) := by
    apply Real.le_sqrt_of_sq_le
    refine (finite_jensen (tensor q) (fun z => |F z - L|)).trans ?_
    simpa only [sq_abs] using hC
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpt (z : I → X) : degreeShort p (w z) a ≤
      |p a - L/n| + |F z - L|/n + p a * factoryBad blocks w z := by
    unfold degreeShort
    apply max_le (by unfold factoryBad; split <;> positivity)
    by_cases h : Nonempty (FactoryPacking (fun i => blocks i (z i)) (w z))
    · obtain ⟨P⟩ := h
      have hcnt : F z ≤ (histogram (pairDegree (w z)) a : ℝ) := by
        unfold F factoryDegree
        exact_mod_cast P.count_le ha
      have hz := div_le_div_of_nonneg_right hcnt hn'.le
      unfold pairFrequency factoryBad
      have hkeep : Nonempty (FactoryPacking (fun i => blocks i (z i)) (w z)) := ⟨P⟩
      simp only [ite_eq_left hkeep, mul_zero, add_zero]
      have hdev : L/(n:ℝ) - F z/n ≤ |F z - L|/n := by
        calc
          _ = -(F z - L)/n := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (neg_le_abs (F z - L)) hn'.le
      linarith only [hz, le_abs_self (p a - L/n), hdev]
    · unfold factoryBad
      rw [ite_eq_right h, mul_one]
      have hfreq : 0 ≤ pairFrequency (w z) a := by unfold pairFrequency; positivity
      linarith only [hfreq, abs_nonneg (p a - L/n), div_nonneg (abs_nonneg (F z - L)) hn'.le]
  refine (Probe.mono (tensor q) hpt).trans ?_
  rw [Probe.add, Probe.add, avg_const, Probe.scale]
  have hdivide : avg (tensor q) (fun z => |F z-L|/n) =
      avg (tensor q) (fun z => |F z-L|)/n := by
    simp only [div_eq_mul_inv, Probe.scale_right]
  rw [hdivide]
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right habs hn'.le)) le_rfl

section Sequence
variable {K Z W : ℕ → Type}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (Z i)] [∀ i, Fintype (W i)]
    {N M B : ℕ → ℕ}

/-- Vanishing degree shortfall for independent physical macros. The
failure probability refers to the same unconditioned public draw. -/
theorem source_shortfall_zero
    (q : ∀ i, K i → Probe.Law (Z i)) (blocks : ∀ i, K i → Z i → PairWord (W i) (B i))
    (w : ∀ i, (K i → Z i) → PairWord (Fin (N i)) (M i))
    (hn : ∀ i, 0 < N i) {p : ℕ → ℝ} {a : ℕ} (ha : 0 < a) (hp : 0 ≤ p a)
    (hMean : Tendsto (fun i => factoryMean (q i) (blocks i) (N i) a) atTop (𝓝 (p a)))
    (hScale : Tendsto (fun i => √((Fintype.card (K i) : ℝ) *
      (Fintype.card (W i) : ℝ)^2 / 2) / N i) atTop (𝓝 0))
    (hFail : Tendsto (fun i => avg (tensor (q i)) (factoryBad (blocks i) (w i))) atTop (𝓝 0)) :
    Tendsto (fun i => avg (tensor (q i)) (fun z => degreeShort p (w i z) a)) atTop (𝓝 0) := by
  have hBias := ((tendsto_const_nhds (x := p a)).sub hMean).abs
  have h := (hBias.add hScale).add (hFail.const_mul (p a))
  simp only [sub_self, abs_zero, add_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => Probe.nonneg _ (fun z => le_max_left 0 _))
    (fun i => source_shortfall_bound (q i) (blocks i) (w i) ha hp (hn i))

variable {H R : ℕ → ℕ} {k : ℕ} {d : ℝ}

/-- Apply the ER raw-repair transfer directly to independent packed
macros. The degree-shortfall premise of the general factory transfer
is supplied by the actual macro count estimate above. -/
theorem raw_of_macro_factory
    (q : ∀ i, K i → Probe.Law (Z i)) (blocks : ∀ i, K i → Z i → PairWord (W i) (B i))
    (w : ∀ i, (K i → Z i) → PairWord (Fin (host i)) (M i))
    (Q : ∀ i, (K i → Z i) → Probe.Law (ObservedPairs (M i) (H i)))
    (hd : 0 < d)
    (hDens : Tendsto (fun i => 2*(M i:ℝ)/host i) atTop (𝓝 d))
    (hCost : Tendsto (fun i => avg (tensor (q i)) (fun z => Response.SATGraph.flatCost (Q i z)) /
      (host i:ℝ)) atTop (𝓝 0))
    (hBudget : Tendsto (fun i => ((R i:ℝ)+H i)/(host i:ℝ)) atTop (𝓝 0))
    (hColour : ∀ᶠ i : ℕ in atTop, 3/4 ≤ avg (tensor (q i)) (fun z =>
      avg (Q i z) (oldPairPossible k (R i) (w i z))))
    (hMean : ∀ a : ℕ, 0 < a → Tendsto (fun i => factoryMean (q i) (blocks i) (host i) a)
      atTop (𝓝 (poissonMass d a)))
    (hScale : Tendsto (fun i => √((Fintype.card (K i) : ℝ) *
      (Fintype.card (W i) : ℝ)^2 / 2) / host i) atTop (𝓝 0))
    (hFail : Tendsto (fun i => avg (tensor (q i)) (factoryBad (blocks i) (w i))) atTop (𝓝 0)) :
    RawRepair k d := by
  refine raw_of_public_factory (fun i => tensor (q i)) w Q hd hDens hCost hBudget hColour ?_
  intro a ha
  exact source_shortfall_zero q blocks w (fun i => NeZero.pos (host i)) ha
    (by unfold poissonMass; positivity) (hMean a ha) hScale hFail

end Sequence

end Response.ERLower
