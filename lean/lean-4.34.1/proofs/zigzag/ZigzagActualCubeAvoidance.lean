module

public import ZigzagActualCubeGeometry
@[expose] public section

/-! The second-order logarithmic expansion for the true retained tagged
law, with the three-label error charged directly to the two-seed bound. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ} [LinearOrder (Label n b)]

def taggedEarlier (R : ER.Edges n) (T : Finset (Label n b)) (s : Label n b) : Finset (Label n b) :=
  cubeEarlierNeighbors (fun t => taggedCubeSupport R {t}) T s

theorem taggedEarlier_subset (R : ER.Edges n) (T : Finset (Label n b))
    (ret : ∀ s ∈ T, retained R s) (s : Label n b) :
    taggedEarlier R T s ⊆ (overlapNeighbors 2 s).filter (retained R) := by
  intro t ht
  have h := mem_filter.mp ht
  have e := cubePredecessors_mem h.1
  have st : s ≠ t := e.2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,st,?_⟩,ret t e.1⟩
  rw [pairOverlap,inter_comm]
  exact labelOverlap_of_meet (taggedCubeSupport_overlap R st h.2)

def retainedPairCharge (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) : ℝ :=
  ∑ s ∈ univ.filter (retained R), ∑ t ∈ (overlapNeighbors 2 s).filter (retained R), taggedPair R θ z s t

set_option maxHeartbeats 800000 in
theorem taggedCube_log_avoidance (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) (T : Finset (Label n b)) (ret : ∀ s ∈ T, retained R s)
    (pmax : ℝ) (pnn : 0 ≤ pmax) (small : pmax ≤ 1/2)
    (maximal : ∀ s ∈ T, taggedMarginal R θ z s ≤ pmax)
    (row : ∀ s ∈ T, (∑ t ∈ (overlapNeighbors 2 s).filter (retained R), taggedMarginal R θ z t) ≤ 1/2) :
    |log (oddsProbability (taggedCube R) (taggedCubeOdds θ z) (cubeAvoid (fun t => taggedCubeSupport R {t}) T)) +
      (∑ s ∈ T, taggedMarginal R θ z s) -
        ∑ s ∈ T, ∑ t ∈ taggedEarlier R T s, (taggedPair R θ z s t-taggedMarginal R θ z s*taggedMarginal R θ z t)| ≤
      8*retainedTripleCharge R θ z+2*pmax*retainedPairCharge R θ z+
        2*(∑ s ∈ T, (taggedMarginal R θ z s)^2) := by
  let B := taggedCube (b:=b) R
  let odds := taggedCubeOdds θ z
  let support (s : Label n b) := taggedCubeSupport R {s}
  let N := cubeEarlierNonneighbors support T
  let J := taggedEarlier R T
  let T' := (univ : Finset (Label n b)).filter (retained R)
  let m := taggedMarginal R θ z
  let pair := taggedPair R θ z
  let triple := taggedTriple R θ z
  have Jsub (s : Label n b) := taggedEarlier_subset R T ret s
  have Tsub : T ⊆ T' := fun s hs => mem_filter.mpr ⟨mem_univ _,ret s hs⟩
  have mn (s : Label n b) : 0 ≤ m s := by unfold m taggedMarginal tiltedAbsence fieldNormaliser; positivity [nn s]
  have pn (s t : Label n b) : 0 ≤ pair s t := by unfold pair taggedPair tiltedAbsence fieldNormaliser; positivity [nn s,nn t]
  have tn (s t u : Label n b) : 0 ≤ triple s t u := by
    unfold triple taggedTriple tiltedAbsence fieldNormaliser
    positivity [nn s,nn t,nn u]
  have mi (s : Label n b) : cubeMarginal B odds support s = m s := taggedCube_single R θ z nn strict s
  have htJ (s t : Label n b) (ht : t ∈ J s) :
      t ∈ T ∧ s ≠ t ∧ ¬ Disjoint (support t) (support s) :=
    ⟨(cubePredecessors_mem (mem_filter.mp ht).1).1,(cubePredecessors_mem (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩
  have rel (s t : Label n b) (ht : t ∈ J s) : cubePairMass B odds support s t = pair s t :=
    cubePairMass_tagged R θ z nn strict (htJ s t ht).2.1
  have axes (s t k : Label n b) (ht : t ∈ J s) (hk : k ∈ T) (sk : s ≠ k) (neq : t ≠ k)
      (meet : ¬ Disjoint (support k) (support s) ∨ ¬ Disjoint (support k) (support t)) :
      k ∈ (thirdNeighbors R s t).filter (fun k => k ≠ s ∧ k ≠ t) ∧ cubeTripleMass B odds support s t k = triple s t k :=
    ⟨taggedCube_third R sk neq (ret k hk) meet,
      cubeTripleMass_tagged R θ z nn strict (htJ s t ht).2.1 sk neq⟩
  have H := cubeLog_avoidance_error B odds (taggedCubeOdds_nonneg θ z nn strict) support
    (fun s => taggedCubeSupport_sub R {s}) T (fun s _ => taggedCubeSupport_nonempty R s) pmax small
    (fun s hs => (mi s).trans_le (maximal s hs))
    (fun s hs => by
      change (∑ t ∈ J s, cubeMarginal B odds support t) ≤ 1/2
      simp only [mi]
      exact (sum_le_sum_of_subset_of_nonneg (Jsub s) (fun t _ _ => mn t)).trans (row s hs))
  dsimp only at H
  change |log (oddsProbability B odds (cubeAvoid support T)) + (∑ s ∈ T, cubeMarginal B odds support s) -
    ∑ s ∈ T, ∑ t ∈ J s, (cubePairMass B odds support s t-cubeMarginal B odds support s*cubeMarginal B odds support t)| ≤ _ at H
  have pair_eq (s : Label n b) :
      (∑ t ∈ J s, (cubePairMass B odds support s t-m s*m t)) =
        ∑ t ∈ J s, (pair s t-m s*m t) :=
    sum_congr rfl fun t ht => by rw [rel s t ht]
  simp only [mi,pair_eq] at H
  refine H.trans ?_
  let charge (s : Label n b) (t : Label n b) :=
    ∑ k ∈ (thirdNeighbors R s t).filter (fun k => k ≠ s ∧ k ≠ t), triple s t k
  have charge_nn (s t : Label n b) : 0 ≤ charge s t := sum_nonneg fun k _ => tn s t k
  have w (s t : Label n b) (ht : t ∈ J s) :
      (∑ k ∈ @Finset.erase (Label n b) (Classical.decEq _) (J s) t, cubeTripleMass B odds support s t k) ≤ charge s t := by
    have kl (k : Label n b) (hk : k ∈ @Finset.erase (Label n b) (Classical.decEq _) (J s) t) := by
      have he := (@Finset.mem_erase _ (Classical.decEq _) _ _ _).mp hk
      exact axes s t k ht (htJ s k he.2).1 (htJ s k he.2).2.1 he.1.symm (Or.inl (htJ s k he.2).2.2)
    refine (sum_congr rfl (fun k hk => (kl k hk).2)).trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => (kl k hk).1) (fun k _ _ => tn s t k)
  have a (s t : Label n b) (ht : t ∈ J s) :
      (∑ k ∈ (N s).filter (fun k => ¬ Disjoint (support k) (support t)),
        cubeTripleMass B odds support s t k) ≤ charge s t := by
    have kl (k : Label n b) (hk : k ∈ (N s).filter (fun k => ¬ Disjoint (support k) (support t))) := by
      have h := mem_filter.mp hk
      have n := mem_filter.mp h.1
      have prev := cubePredecessors_mem n.1
      have ne : t ≠ k := by
        intro eq
        subst k
        exact (htJ s t ht).2.2 n.2
      exact axes s t k ht prev.1 prev.2 ne (Or.inr h.2)
    refine (sum_congr rfl (fun k hk => (kl k hk).2)).trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => (kl k hk).1) (fun k _ _ => tn s t k)
  calc
    _ ≤ ∑ s ∈ T, (8*(∑ t ∈ J s, charge s t)+2*pmax*(∑ t ∈ J s, pair s t)+2*(m s)^2) := by
      refine sum_le_sum fun s _ => ?_
      change 6*(∑ t ∈ J s, ∑ k ∈ @Finset.erase (Label n b) (Classical.decEq _) (J s) t,
        cubeTripleMass B odds support s t k) + 2*(∑ t ∈ J s, ∑ k ∈ (N s).filter (fun k => ¬ Disjoint (support k) (support t)),
        cubeTripleMass B odds support s t k) + 2*pmax*(∑ t ∈ J s, cubePairMass B odds support s t)+2*(m s)^2 ≤ _
      rw [sum_congr rfl (rel s)]
      have h₁ := sum_le_sum (w s)
      have h₂ := sum_le_sum (a s)
      linarith
    _ ≤ _ := by
      have ht : (∑ s ∈ T, ∑ t ∈ J s, charge s t) ≤ retainedTripleCharge R θ z :=
        (sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg (Jsub s) (fun t _ _ => charge_nn s t)).trans
          (sum_le_sum_of_subset_of_nonneg Tsub (fun s _ _ => sum_nonneg fun t _ => charge_nn s t))
      have hp : (∑ s ∈ T, ∑ t ∈ J s, pair s t) ≤ retainedPairCharge R θ z :=
        (sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg (Jsub s) (fun t _ _ => pn s t)).trans
          (sum_le_sum_of_subset_of_nonneg Tsub (fun s _ _ => sum_nonneg fun t _ => pn s t))
      simp only [sum_add_distrib,← mul_sum]
      exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 8 by norm_num))
        (mul_le_mul_of_nonneg_left hp (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) pnn))) _

end Response.Zigzag.Replica.FibreRepair
