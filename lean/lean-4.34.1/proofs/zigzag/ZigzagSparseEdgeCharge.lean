module

public import ZigzagSparseCharge
public import ZigzagPlacementEdges
public import Response.ER.Sandwich
@[expose] public section

/-! The common forced-edge charge is negligible on the main
sparse range and of order (b²) over both tails. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem cellPairCount_le_width {I J X : Type} (A : Finset (CellWitness I J X)) (b : ℕ)
    (h : ∀ c ∈ A, (cellVertices c).card ≤ b) : cellPairCount A ≤ b*cellOccupancy A := by
  unfold cellPairCount cellOccupancy
  rw [mul_sum]
  refine sum_le_sum fun c hc => ?_
  exact (Nat.choose_le_pow _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ (h c hc))

theorem cellPairCount_small_bound {x b j K : ℕ} (V : Finset (Fin x)) (rows cols : Finset (Block x))
    (rsub : ∀ D ∈ rows, D ⊆ V) (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b)
    (hb : 2 ≤ b) (σ : Equiv.Perm V)
    (co : (topMatches V (topBlocks rows b) (topBlocks cols b) σ).card = j)
    (occ : cellOccupancy (remainingCells V rows cols b σ) ≤ K) :
    cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ) ≤ b^2*j+b*K := by
  have e := cellPairCount_top_split rows cols hb rsub rCap cCap σ
  change cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ) =
    b.choose 2*(topMatches V (topBlocks rows b) (topBlocks cols b) σ).card +
      cellPairCount (remainingCells V rows cols b σ) at e
  rw [e,co]
  have o := cellPairCount_le_width (remainingCells V rows cols b σ) b (fun c hc => (mem_filter.mp hc).2.le)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.choose_le_pow b 2))
    (o.trans (Nat.mul_le_mul_left _ occ))

theorem pair_count_lower {x : ℕ} (hx : 2 ≤ x) : (x:ℝ)^2/4 ≤ ((ER.pairs x).card:ℝ) := by
  have e := congrArg (fun n : ℕ => (n:ℝ)) (ER.Fixed.pairs_size x)
  push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at e
  have a : (2:ℝ) ≤ x := by exact_mod_cast hx
  nlinarith only [e,mul_nonneg (sub_nonneg.mpr a) (Nat.cast_nonneg (α:=ℝ) x)]

theorem pair_count_upper (x : ℕ) : ((ER.pairs x).card:ℝ) ≤ (x:ℝ)^2/2 := by
  by_cases h : 0 < x
  · have e := congrArg (fun n : ℕ => (n:ℝ)) (ER.Fixed.pairs_size x)
    push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at e
    nlinarith only [e,Nat.cast_nonneg (α:=ℝ) x]
  · have e : x = 0 := by omega
    subst x
    norm_num [ER.pairs]

theorem pairColumns_eq_internal {x : ℕ} (P : Finset (Block x))
    (pd : (P : Set (Block x)).PairwiseDisjoint id) :
    pairColumns (fun D : P => D.val) = (internal P).card := by
  have ed : (P : Set (Block x)).PairwiseDisjoint inside := by
    intro U hU V hV ne
    refine disjoint_left.mpr fun e he hE => ?_
    exact disjoint_left.mp (show Disjoint U V from pd hU hV ne)
      (mem_product.mp (mem_filter.mp he).1).1 (mem_product.mp (mem_filter.mp hE).1).1
  unfold pairColumns internal
  rw [card_biUnion ed]
  simp_rw [inside_size]
  rw [← attach_eq_univ]
  exact sum_attach _ (fun D : Block x => D.card.choose 2)

theorem placementEdgeExponent_le_forced {x f : ℕ} (hx : 2 ≤ x) (rows cols : Finset (Block x))
    (rd : (rows : Set (Block x)).PairwiseDisjoint id) (cd : (cols : Set (Block x)).PairwiseDisjoint id)
    (rf : (internal rows).card = f) (cf : (internal cols).card = f) :
    placementEdgeExponent univ rows cols ≤ (f:ℝ)^2/(ER.pairs x).card := by
  have np : 0 < ((ER.pairs x).card:ℝ) := (by positivity : 0 < (x:ℝ)^2/4).trans_le (pair_count_lower hx)
  have rwR : pairRows univ (fun D : rows => D.val) = f := by
    simp only [pairRows,inter_univ]
    exact (pairColumns_eq_internal rows rd).trans rf
  have rwC : pairColumns (fun D : cols => D.val) = f := (pairColumns_eq_internal cols cd).trans cf
  unfold placementEdgeExponent
  rw [rwR,rwC,card_univ,Fintype.card_fin]
  apply (div_le_div_iff₀ (by positivity) np).mpr
  have h := mul_le_mul_of_nonneg_left (pair_count_upper x) (show 0 ≤ 2*(f:ℝ)^2 by positivity)
  nlinarith only [h]

theorem highEdgeTilt_le {x b f : ℕ} (hx : 2 ≤ x) (fbound : (f:ℝ) ≤ (x:ℝ)*b) :
    2*(f:ℝ)/(ER.pairs x).card ≤ 8*((b:ℝ)/(x:ℝ)) := by
  have xn : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have np : 0 < ((ER.pairs x).card:ℝ) := (by positivity : 0 < (x:ℝ)^2/4).trans_le (pair_count_lower hx)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ np xn).mpr
  have e := mul_le_mul_of_nonneg_left (pair_count_lower hx) (show 0 ≤ 8*(b:ℝ) by positivity)
  have f := mul_le_mul_of_nonneg_right fbound (show 0 ≤ 2*(x:ℝ) by positivity)
  nlinarith only [e,f]

theorem highSparse_edgeCharge_window {x b J K : ℕ → ℕ} {a δ ζ η : ℝ} (h : Peak x b a)
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ)) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (δp : 0 < δ) (ζh : ζ < 1) (ep : 0 < η) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Block (x i))) (f : ℕ)
      (σ : Equiv.Perm (univ : Finset (Fin (x i)))),
      (rows : Set (Block (x i))).PairwiseDisjoint id →
      (cols : Set (Block (x i))).PairwiseDisjoint id →
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) → (internal rows).card = f →
      let j := (topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card
      let u := cellOccupancy (remainingCells univ rows cols (b i) σ)
      let g := cellPairCount (activeCells univ (fun i : rows => i.val) (fun i : cols => i.val) σ)
      let T := 2*(f:ℝ)/(ER.pairs (x i)).card
      T*g ≤ 8*(b i:ℝ)^2 ∧ (j ≤ J i → u ≤ K i → T*g ≤ η) := by
  let X := OrderAt.base h.large
  have r := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul (h.small.div X)).mul
    (((h.small.nat 2).mul hJ).add (h.small.mul hK) h.large))
  have hRate : (-1:ℝ)+max (1-δ) ζ < 0 := by
    have p := max_lt (show 1-δ < 1 by linarith) ζh
    linarith only [p]
  have s := r.zero h.large (by simpa only [zero_add,mul_zero,zero_sub] using hRate)
  filter_upwards [peak_geometry h,s.eventually (gt_mem_nhds ep)] with i geom bnd rows cols f σ rd cd rc cc rf
  intro j u g T
  obtain ⟨xp,hb,hlt,_,_,_⟩ := geom
  have xn : 0 < (x i:ℝ) := by exact_mod_cast xp
  have fbound := internal_card_bound rd rc
  rw [rf] at fbound
  have tn : 0 ≤ T := by unfold T; positivity
  have Tbound : T ≤ 8*((b i:ℝ)/(x i:ℝ)) := highEdgeTilt_le (by omega) fbound
  have gu : (g:ℝ) ≤ f := by
    have eq : g = (internal rows ∩ internal (Slots.rename σ.symm cols)).card :=
      (placement_common_edges univ rows cols (fun D _ => subset_univ D) rd cd σ).symm
    rw [eq,← rf]
    exact_mod_cast card_le_card (inter_subset_left : internal rows ∩ internal (Slots.rename σ.symm cols) ⊆ internal rows)
  refine ⟨(mul_le_mul Tbound (gu.trans fbound) (by positivity) (by positivity)).trans_eq (by field_simp [xn.ne']),?_⟩
  intro cj cu
  have eq := cellPairCount_small_bound univ rows cols (fun D _ => subset_univ D) rc cc (by omega) σ rfl cu
  have e : (g:ℝ) ≤ (b i:ℝ)^2*J i+b i*K i := by
    exact_mod_cast eq.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cj) _)
  exact (mul_le_mul Tbound e (by positivity) (by positivity)).trans bnd.le

end Response.Zigzag.Replica.FibreRepair
