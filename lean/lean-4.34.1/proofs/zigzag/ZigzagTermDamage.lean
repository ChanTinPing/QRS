module

public import ZigzagRepairDamage
public import ZigzagDamageWindow
@[expose] public section

/-!
# From a fresh term law to the damage estimate

The fresh law for a chosen term only needs the product upper bound on
joint absences off its internal edges. This converts the prefix
conditional estimates into the sum over labels and internal pairs.
-/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots

variable {n b k : ℕ}

structure AbsenceDominated (F : ER.Edges n) (ν : Graph n → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ ν X
  absence : ∀ S : ER.Edges n, S ⊆ ER.pairs n → Disjoint S F →
    (∑ X ∈ (univ : Finset (Graph n)).filter (fun X => Disjoint X.val S), ν X) ≤
      1 / (2:ℝ)^S.card

private def freshBit (X : Graph n) (e : Edge n) : Bool := decide (e ∈ X.val)

def edgeDamage (Y : Finset (Label n b)) (todo : List (Edge n)) (e : Edge n)
    (X : Graph n) : ℝ :=
  (∑ G, if e ∈ G.val ∧ e ∉ X.val then
    jointMass Y todo ∅ (Zigzag.holes Y) (bitsOn todo (freshBit X)) G else 0) /
      (1/2:ℝ)^todo.length

private def beforeOutside (pre : List (Edge n)) (F : ER.Edges n) (t : Label n b) : ER.Edges n :=
  (inside t.val ∩ pre.toFinset) \ F

private theorem edgeDamage_le (Y : Finset (Label n b)) (pre post : List (Edge n))
    (e : Edge n) (F : ER.Edges n) (X : Graph n)
    (free : FreeEdges Y (pre ++ e::post) ∅ (Zigzag.holes Y)) :
    edgeDamage Y (pre ++ e::post) e X ≤ ∑ t ∈ (univ : Finset (Label n b)).filter
      (fun t => e ∈ inside t.val),
        if Disjoint X.val (beforeOutside pre F t) then
          1 / (2:ℝ)^(required Y pre.toFinset e t).card else 0 := by
  by_cases hx : e ∈ X.val
  · unfold edgeDamage
    simp only [hx, not_true_eq_false, and_false, ite_false, sum_const_zero, zero_div]
    exact sum_nonneg fun _ _ => by split <;> positivity
  have hbit : freshBit X e = false := decide_eq_false hx
  have step := add_probability_le_prefix Y pre post ∅ (Zigzag.holes Y) e (freshBit X) hbit free
  refine (show edgeDamage Y (pre ++ e::post) e X ≤ _ by
    simpa only [edgeDamage, hx, not_false_eq_true, and_true] using step).trans ?_
  let valid := (univ : Finset (Label n b)).filter fun t => e ∈ inside t.val
  let pass := valid.filter fun t => Disjoint X.val (beforeOutside pre F t)
  let C := candidates Y (freshPresent pre (freshBit X)) e
  have sub : C ⊆ pass := by
    intro t ht
    obtain ⟨_,_,hit,dis⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hit⟩,disjoint_left.mpr ?_⟩
    intro f hX hf
    have legs := mem_inter.mp (mem_sdiff.mp hf).1
    exact disjoint_left.mp dis
      (mem_filter.mpr ⟨legs.2, decide_eq_true hX⟩) legs.1
  have eq (t : Label n b) : required Y (Zigzag.holes Y ∪ pre.toFinset) e t =
      required Y pre.toFinset e t := by
    ext f
    simp only [required, mem_sdiff, mem_union]
    tauto
  simp only [prefixBound, empty_union, eq, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

private theorem candidate_cost_le (Y : Finset (Label n b)) (pre : List (Edge n)) {e : Edge n}
    (F : ER.Edges n) (he : e ∈ F) (t : Label n b) :
    (1 / (2:ℝ)^(required Y pre.toFinset e t).card) *
      (1 / (2:ℝ)^(beforeOutside pre F t).card) ≤
      Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card := by
  let H := Hazard.free Y t
  let D := H \ F
  let R := required Y pre.toFinset e t
  let S := beforeOutside pre F t
  have sub : D ⊆ R ∪ S := by
    intro z hz
    have ⟨hh,hf⟩ : z ∈ H ∧ z ∉ F := mem_sdiff.mp hz
    have ⟨hi,hy⟩ : z ∈ inside t.val ∧ z ∉ Zigzag.holes Y := mem_sdiff.mp hh
    by_cases past : z ∈ pre.toFinset
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,past⟩,hf⟩)
    · apply mem_union_left _
      refine mem_sdiff.mpr ⟨hi, ?_⟩
      simp only [mem_union, mem_singleton, not_or]
      exact ⟨⟨hy,past⟩,fun eq => hf (eq.symm ▸ he)⟩
  have card : D.card ≤ R.card + S.card := (card_le_card sub).trans (card_union_le _ _)
  change (1 / (2:ℝ)^R.card) * (1 / (2:ℝ)^S.card) ≤ _
  rw [div_mul_div_comm, one_mul, ← pow_add]
  refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) card)).trans ?_
  have eq : 1 / (2:ℝ)^D.card = Hazard.prob Y t * (2:ℝ)^(H ∩ F).card := by
    unfold Hazard.prob
    change _ = (1/(2:ℝ)^H.card) * (2:ℝ)^(H ∩ F).card
    rw [← card_sdiff_add_card_inter H F, pow_add]
    change 1 / (2:ℝ)^D.card =
      1 / ((2:ℝ)^D.card * (2:ℝ)^(H ∩ F).card) * (2:ℝ)^(H ∩ F).card
    field_simp
  rw [eq]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_le_card ?_)) (by
    unfold Hazard.prob
    positivity)
  intro z hz
  exact mem_inter.mpr ⟨(mem_inter.mp hz).2, (mem_sdiff.mp (mem_inter.mp hz).1).1⟩

private theorem mean_edgeDamage_le (Y : Finset (Label n b)) (pre post : List (Edge n))
    (e : Edge n) (F : ER.Edges n) (he : e ∈ F)
    (free : FreeEdges Y (pre ++ e::post) ∅ (Zigzag.holes Y)) (ν : Graph n → ℝ)
    (dom : AbsenceDominated F ν) :
    (∑ X, ν X * edgeDamage Y (pre ++ e::post) e X) ≤
      ∑ t ∈ (univ : Finset (Label n b)).filter (fun t => e ∈ inside t.val),
        Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card := by
  let S := beforeOutside (b:=b) pre F
  let C := (univ : Finset (Label n b)).filter (fun t => e ∈ inside t.val)
  let p (t : Label n b) := 1 / (2:ℝ)^(required Y pre.toFinset e t).card
  refine (sum_le_sum (g:=fun X => ν X * ∑ t ∈ C, if Disjoint X.val (S t) then p t else 0)
    fun X _ => mul_le_mul_of_nonneg_left (edgeDamage_le Y pre post e F X free) (dom.nonneg X)).trans ?_
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  have subset : S t ⊆ ER.pairs n := sdiff_subset.trans (inter_subset_left.trans (inside_subset _))
  have dis : Disjoint (S t) F := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  rw [← sum_filter, ← sum_mul]
  exact (mul_le_mul_of_nonneg_right (dom.absence (S t) subset dis) (by unfold p; positivity)).trans
    ((mul_comm _ _).le.trans (candidate_cost_le Y pre F he t))

def meanDamage (Y : Finset (Label n b)) (F : ER.Edges n) (ν : Graph n → ℝ) : ℝ :=
  ∑ e ∈ F \ Zigzag.holes Y,
    ∑ X, ν X * edgeDamage Y (ER.pairs n \ Zigzag.holes Y).toList e X

/-- With the fresh graph fixed, the repair resamples the actual graph using
the conditional law of its full string of fresh free bits. -/
def repairKernel (Y : Finset (Label n b)) (X G : Graph n) : ℝ :=
  let todo := (ER.pairs n \ Zigzag.holes Y).toList
  jointMass Y todo ∅ (Zigzag.holes Y) (bitsOn todo (freshBit X)) G / (1/2:ℝ)^todo.length

theorem repairKernel_nonneg (Y : Finset (Label n b)) (X G : Graph n) :
    0 ≤ repairKernel Y X G :=
  div_nonneg (jointMass_nonneg Y _ _ _ (initial_free Y) _ _) (by positivity)

theorem repairKernel_total (Y : Finset (Label n b)) (h : (fibre Y).Nonempty) (X : Graph n) :
    ∑ G, repairKernel Y X G = 1 := by
  unfold repairKernel
  rw [← sum_div, (reconstruct Y h).2.1, div_self (by positivity)]

def damagedInternal (Y : Finset (Label n b)) (F : ER.Edges n) (X G : Graph n) : ER.Edges n :=
  (F \ Zigzag.holes Y).filter fun e => e ∈ G.val ∧ e ∉ X.val

/-- The sum of the individual edge damage probabilities is the expected
number of actually added free internal edges. -/
theorem meanDamage_eq (Y : Finset (Label n b)) (F : ER.Edges n) (ν : Graph n → ℝ) :
    meanDamage Y F ν =
      ∑ X, ν X * ∑ G, repairKernel Y X G * ((damagedInternal Y F X G).card:ℝ) := by
  unfold meanDamage
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_sum]
  congr 1
  simp_rw [edgeDamage, sum_div, ite_div, zero_div]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem damage_tail_le (Y : Finset (Label n b)) (F : ER.Edges n) (ν : Graph n → ℝ)
    (nn : ∀ X, 0 ≤ ν X) {t : ℝ} (ht : 0 < t) :
    (∑ X, ν X * ∑ G, if t ≤ ((damagedInternal Y F X G).card:ℝ) then
        repairKernel Y X G else 0) ≤ meanDamage Y F ν / t := by
  rw [meanDamage_eq, sum_div]
  refine sum_le_sum fun X _ => ?_
  rw [mul_div_assoc, sum_div]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun G _ => ?_) (nn X)
  by_cases h : t ≤ ((damagedInternal Y F X G).card:ℝ)
  · rw [ite_eq_left h]
    exact (le_div_iff₀ ht).mpr (mul_le_mul_of_nonneg_left h (repairKernel_nonneg Y X G))
  · rw [ite_eq_right h]
    exact div_nonneg (mul_nonneg (repairKernel_nonneg Y X G) (by positivity)) ht.le

theorem meanDamage_le (Y : Finset (Label n b)) (F : ER.Edges n) (legal : F ⊆ ER.pairs n)
    (ν : Graph n → ℝ) (dom : AbsenceDominated F ν) :
    meanDamage Y F ν ≤ ∑ t, Hazard.prob Y t * ((F ∩ inside t.val).card:ℝ) *
      (2:ℝ)^(F ∩ inside t.val).card := by
  let todo := (ER.pairs n \ Zigzag.holes Y).toList
  unfold meanDamage
  refine (sum_le_sum (g:=fun e => ∑ t ∈ (univ : Finset (Label n b)).filter
      (fun t => e ∈ inside t.val), Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card)
    fun e he => ?_).trans ?_
  · have seen : e ∈ todo := mem_toList.mpr
      (mem_sdiff.mpr ⟨legal (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)
    obtain ⟨pre,post,eq⟩ := List.append_of_mem seen
    have free : FreeEdges Y todo ∅ (Zigzag.holes Y) := initial_free Y
    change (∑ X, ν X * edgeDamage Y todo e X) ≤ _
    rw [eq] at free ⊢
    exact mean_edgeDamage_le Y pre post e F (mem_sdiff.mp he).1 free ν dom
  · simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have sub : (F \ Zigzag.holes Y).filter (fun e => e ∈ inside t.val) ⊆ F ∩ inside t.val :=
      fun e he => mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
    calc
      _ ≤ ((F ∩ inside t.val).card:ℝ) * (Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by unfold Hazard.prob; positivity)
      _ = _ := by ring

theorem meanDamage_placement (Y : Finset (Label n b)) (V : Block n) (P : Finset (Block n))
    (ν : Equiv.Perm V → Graph n → ℝ)
    (dom : ∀ σ, AbsenceDominated (internal (rename σ.symm P)) (ν σ)) :
    (∑ σ, meanDamage Y (internal (rename σ.symm P)) (ν σ)) / V.card.factorial ≤
      damageEnvelope Y V P := by
  unfold damageEnvelope
  refine (div_le_div_of_nonneg_right (sum_le_sum (g:=fun σ => ∑ t, Hazard.prob Y t *
      (internalCount t.val P σ:ℝ) * (2:ℝ)^internalCount t.val P σ) fun σ _ => ?_)
      (by positivity)).trans_eq ?_
  · refine meanDamage_le Y _ (fun e he => ?_) _ (dom σ)
    obtain ⟨D,_,hD⟩ := mem_biUnion.mp he
    exact inside_subset _ hD
  · rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro t _
    simp only [mul_assoc, ← mul_sum, mul_div_assoc]

def properBias (F : ER.Edges n) (w : Graph n → ℝ) (X : Graph n) : ℝ :=
  (if Disjoint X.val F then w X else 0) / ∑ G, if Disjoint G.val F then w G else 0

theorem properBias_total (F : ER.Edges n) (w : Graph n → ℝ) (pos : ∀ X, 0 < w X) :
    ∑ X, properBias F w X = 1 := by
  let empty : Graph n := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have h : 0 < ∑ X : Graph n, if Disjoint X.val F then w X else 0 := by
    refine (show 0 < if Disjoint empty.val F then w empty else 0 by
      simpa [empty] using pos empty).trans_le ?_
    apply single_le_sum (f:=fun X => if Disjoint X.val F then w X else 0)
    · intro X _
      split
      · exact (pos X).le
      · exact le_rfl
    · exact mem_univ empty
  unfold properBias
  rw [← sum_div, div_self h.ne']

/-- Increasing weights on present edges preserve the upper bound for
specified absences on edges outside the forced internal set. -/
theorem properBias_dominated (F : ER.Edges n) (w : Graph n → ℝ) (nn : ∀ X, 0 ≤ w X)
    (mono : ∀ X Z, X.val ⊆ Z.val → w X ≤ w Z) : AbsenceDominated F (properBias F w) := by
  let g (X : Graph n) := if Disjoint X.val F then w X else 0
  have hg (X) : 0 ≤ g X := by unfold g; split; exact nn X; exact le_rfl
  have hn : 0 ≤ ∑ X, g X := sum_nonneg fun X _ => hg X
  refine ⟨fun X => div_nonneg (hg X) hn, ?_⟩
  intro S sfree ds
  have same (X : Graph n) : Disjoint (cleared S X).val F ↔ Disjoint X.val F := by
    refine ⟨fun h => disjoint_left.mpr fun e hx hf => ?_, fun h => h.mono_left sdiff_subset⟩
    have off : e ∉ S := fun hs => disjoint_left.mp ds hs hf
    exact disjoint_left.mp h (mem_sdiff.mpr ⟨hx, off⟩) hf
  have dec (X) : g (cleared S X) ≤ g X := by
    unfold g
    by_cases h : Disjoint X.val F
    · rw [ite_eq_left ((same X).mpr h), ite_eq_left h]
      exact mono _ _ sdiff_subset
    · rw [ite_eq_right (fun a => h ((same X).mp a)), ite_eq_right h]
  have le : (2:ℝ)^S.card *
        (∑ X ∈ (univ : Finset (Graph n)).filter (fun X => Disjoint X.val S), g X) ≤ ∑ X, g X := by
    rw [sum_filter, ← cleared_sum S sfree g]
    exact sum_le_sum fun X _ => dec X
  change (∑ X ∈ (univ : Finset (Graph n)).filter (fun X => Disjoint X.val S),
    g X / (∑ Z, g Z)) ≤ _
  rw [← sum_div]
  by_cases zero : (∑ X, g X) = 0
  · rw [zero, div_zero]
    positivity
  · have mean_pos : 0 < ∑ X, g X := lt_of_le_of_ne hn (Ne.symm zero)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, ← mul_div_assoc]
    exact (div_le_one mean_pos).mpr le

theorem meanDamage_placement_of_monotone (Y : Finset (Label n b)) (V : Block n)
    (P : Finset (Block n)) (w : Equiv.Perm V → Graph n → ℝ)
    (nn : ∀ σ X, 0 ≤ w σ X)
    (mono : ∀ σ X Z, X.val ⊆ Z.val → w σ X ≤ w σ Z) :
    (∑ σ, meanDamage Y (internal (rename σ.symm P))
      (properBias (internal (rename σ.symm P)) (w σ))) / V.card.factorial ≤
      damageEnvelope Y V P :=
  meanDamage_placement Y V P _ fun σ => properBias_dominated _ _ (nn σ) (mono σ)

/-- Equation (9), with a uniform power saving for the actual repaired law
of an untruncated monotone fresh term. The bad event depends only on the
observed graph, so the profile and field may be selected from its labels. -/
theorem meanDamage_window {u b : ℕ → ℕ} {a v : ℝ} (h : Peak u b a)
    (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hv : max (a-1) (1/5) < v) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) =>
      ∃ (V : Block (u i)) (P : Finset (Block (u i))) (k : ℕ)
        (w : Equiv.Perm V → Graph (u i) → ℝ),
        P ∈ parts V (b i) k ∧ 949*u i ≤ 1000*V.card ∧
        (∀ σ X, 0 ≤ w σ X) ∧ (∀ σ X Z, X.val ⊆ Z.val → w σ X ≤ w σ Z) ∧
        (u i:ℝ)^v < (∑ σ, meanDamage (seen G (b i)) (internal (rename σ.symm P))
          (properBias (internal (rename σ.symm P)) (w σ))) / V.card.factorial) := by
  refine rare.sub (damageEnvelope_window h ha ha' hv) (Filter.Eventually.of_forall fun i G hG => ?_)
  obtain ⟨V,P,k,w,hp,large,nn,mono,high⟩ := (mem_filter.mp hG).2
  exact mem_filter.mpr ⟨mem_univ _,V,P,k,hp,large,
    high.trans_le (meanDamage_placement_of_monotone _ V P w nn mono)⟩

theorem meanDamage_window_fraction {u b : ℕ → ℕ} {a v ρ d : ℝ} (h : Peak u b a)
    (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hρ : (1/2:ℝ) ≤ ρ) (hd : 0 ≤ d) (hd' : d ≤ 1/5)
    (cost : -(29/10:ℝ) * Real.log ρ ≤ d) (hv : max (a-1) d < v) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) =>
      ∃ (V : Block (u i)) (P : Finset (Block (u i))) (k : ℕ)
        (w : Equiv.Perm V → Graph (u i) → ℝ),
        P ∈ parts V (b i) k ∧ ρ*u i ≤ ((V.card-b i:ℕ):ℝ) ∧
        (∀ σ X, 0 ≤ w σ X) ∧ (∀ σ X Z, X.val ⊆ Z.val → w σ X ≤ w σ Z) ∧
        (u i:ℝ)^v < (∑ σ, meanDamage (seen G (b i)) (internal (rename σ.symm P))
          (properBias (internal (rename σ.symm P)) (w σ))) / V.card.factorial) := by
  refine rare.sub (damageEnvelope_window_fraction h ha ha' hρ hd hd' cost hv)
    (Filter.Eventually.of_forall fun i G hG => ?_)
  obtain ⟨V,P,k,w,hp,large,nn,mono,high⟩ := (mem_filter.mp hG).2
  exact mem_filter.mpr ⟨mem_univ _,V,P,k,hp,large,
    high.trans_le (meanDamage_placement_of_monotone _ V P w nn mono)⟩

def residualIndependentSets (V : Block n) (c : ℕ) (X : Graph n) : Finset (Label n c) :=
  univ.filter (fun t => t.val ⊆ V ∧ Disjoint X.val (inside t.val))

/-- The untruncated weighted term of VII §2, with a centered edge count
and a centered count of independent sets of the top residual size. -/
def sparseWeight (V : Block n) (c : ℕ) (θ β edgeMean setMean : ℝ) (X : Graph n) : ℝ :=
  Real.exp (θ * (((X.val ∩ inside V).card:ℝ) - edgeMean) - β *
    (((residualIndependentSets V c X).card:ℝ) - setMean))

theorem sparseWeight_pos (V : Block n) (c : ℕ) (θ β edgeMean setMean : ℝ) (X : Graph n) :
    0 < sparseWeight V c θ β edgeMean setMean X := Real.exp_pos _

theorem sparseWeight_mono (V : Block n) (c : ℕ) {θ β : ℝ} (edgeMean setMean : ℝ)
    (hθ : 0 ≤ θ) (hβ : 0 ≤ β) {X Z : Graph n} (sub : X.val ⊆ Z.val) :
    sparseWeight V c θ β edgeMean setMean X ≤ sparseWeight V c θ β edgeMean setMean Z := by
  have edges : (X.val ∩ inside V).card ≤ (Z.val ∩ inside V).card := card_le_card
    (fun e he => mem_inter.mpr ⟨sub (mem_inter.mp he).1,(mem_inter.mp he).2⟩)
  have sets : (residualIndependentSets V c Z).card ≤ (residualIndependentSets V c X).card := by
    unfold residualIndependentSets
    apply card_le_card
    intro t ht
    have ⟨hV,dis⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,hV,dis.mono_left sub⟩
  exact Real.exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast edges) _) hθ)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast sets) _) hβ))

end Response.Zigzag.Replica.FibreRepair
