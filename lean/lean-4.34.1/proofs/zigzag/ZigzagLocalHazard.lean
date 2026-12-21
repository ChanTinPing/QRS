module

public import ZigzagConditionalUnion
public import ZigzagWeightedHazard
@[expose] public section

/-! The covariance correction to one ordered hazard, with the errors
charged to repeated neighbors and distinct connected triples. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X]

def cubeMarginal (B : Finset X) (odds : X → ℝ) (support : I → Finset X) (i : I) : ℝ :=
  oddsProbability B odds (fun S => support i ⊆ S)

def cubePairMass (B : Finset X) (odds : X → ℝ) (support : I → Finset X) (i j : I) : ℝ :=
  oddsProbability B odds (fun S => support i ⊆ S ∧ support j ⊆ S)

def cubeTripleMass (B : Finset X) (odds : X → ℝ) (support : I → Finset X) (i j k : I) : ℝ :=
  oddsProbability B odds (fun S => support i ⊆ S ∧ support j ⊆ S ∧ support k ⊆ S)

set_option maxHeartbeats 600000 in
theorem cubeLocal_hazard_error (B : Finset X) (odds : X → ℝ) (nn : ∀ x, 0 ≤ odds x)
    (support : I → Finset X) (sub : ∀ i, support i ⊆ B)
    (N J : Finset I) (i : I) (dis : ∀ k ∈ N, Disjoint (support k) (support i))
    (nonempty : ∀ k ∈ N, (support k).Nonempty)
    (pmax : ℝ) (maximal : ∀ j ∈ J, cubeMarginal B odds support j ≤ pmax)
    (small : (∑ j ∈ J, cubeMarginal B odds support j) ≤ 1/2) :
    let m := cubeMarginal B odds support
    let pair := cubePairMass B odds support
    let triple := cubeTripleMass B odds support
    let h := cubeCond B odds (cubeAvoid support (N ∪ J)) (fun S => support i ⊆ S)
    let within := ∑ j ∈ J, ∑ k ∈ J.erase j, triple i j k
    let across := ∑ j ∈ J, ∑ k ∈ N.filter (fun k => ¬ Disjoint (support k) (support j)), triple i j k
    |h - (m i - ∑ j ∈ J, (pair i j - m i*m j))| ≤
      6*within+2*across+2*pmax*(∑ j ∈ J, pair i j) := by
  intro m pair triple h within across
  let E (j : I) (S : Finset X) := support j ⊆ S
  let c := cubeCond B odds (cubeAvoid support N)
  let M (S : Finset X) := ∃ j ∈ J, E j S
  let a := ∑ j ∈ J, c (E j)
  let b := ∑ j ∈ J, c (fun S => E i S ∧ E j S)
  let a₀ := ∑ j ∈ J, m j
  let b₀ := ∑ j ∈ J, pair i j
  let u := c M
  let v := c (fun S => E i S ∧ M S)
  let p := m i
  have pos := oddsProbability_avoid_positive B odds nn support N nonempty
  have pnn : 0 ≤ p := oddsProbability_nonneg B odds nn _
  have a₀nn : 0 ≤ a₀ := sum_nonneg fun j _ => oddsProbability_nonneg B odds nn (E j)
  have b₀nn : 0 ≤ b₀ := sum_nonneg fun j _ => oddsProbability_nonneg B odds nn (fun S => E i S ∧ E j S)
  have la : a ≤ a₀ := sum_le_sum fun j _ =>
    cubeCond_avoid_mono B odds nn support N (E j) (fun _ _ incl _ h => h.trans incl) pos
  have lb : b ≤ b₀ := sum_le_sum fun j _ =>
    cubeCond_avoid_mono B odds nn support N (fun S => E i S ∧ E j S)
      (fun _ _ incl _ h => ⟨h.1.trans incl,h.2.trans incl⟩) pos
  have ha := cubeCond_union_bounds B odds nn (cubeAvoid support N) J E
  have hb := cubeCond_union_bounds B odds nn (cubeAvoid support N) J (fun j S => E i S ∧ E j S)
  have veq : (fun S => ∃ j ∈ J, E i S ∧ E j S) = (fun S => E i S ∧ M S) := by
    funext S
    apply propext
    constructor
    · rintro ⟨j,hj,h,h'⟩
      exact ⟨h,j,hj,h'⟩
    · rintro ⟨h,j,hj,h'⟩
      exact ⟨j,hj,h,h'⟩
  dsimp only at ha hb
  rw [veq] at hb
  have extend (A : Finset X → Prop) (mono : ∀ S T : Finset X, S ⊆ T → T ⊆ B → A S → A T) :
      p*oddsProbability B odds A ≤ oddsProbability B odds (fun S => E i S ∧ A S) :=
    oddsProbability_extend_product B odds nn (support i) A mono
  have charge1 : p*(a-u) ≤ within := by
    refine (mul_le_mul_of_nonneg_left ha.2.2 pnn).trans ?_
    simp only [mul_sum]
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    exact (mul_le_mul_of_nonneg_left (cubeCond_avoid_mono B odds nn support N _
      (fun _ _ incl _ h => ⟨h.1.trans incl,h.2.trans incl⟩) pos) pnn).trans
      (extend _ (fun _ _ incl _ h => ⟨h.1.trans incl,h.2.trans incl⟩))
  have charge2 : b-v ≤ within := by
    refine hb.2.2.trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_)
    refine (cubeCond_avoid_mono B odds nn support N _ (fun _ _ incl _ h =>
      ⟨⟨h.1.1.trans incl,h.1.2.trans incl⟩,h.2.1.trans incl,h.2.2.trans incl⟩) pos).trans_eq ?_
    exact oddsProbability_congr B odds (fun _ _ => by unfold E; tauto)
  have pa : p*a ≤ b₀ := by
    refine (mul_le_mul_of_nonneg_left la pnn).trans ?_
    unfold a₀ b₀
    rw [mul_sum]
    exact sum_le_sum fun j _ => extend (E j) (fun _ _ incl _ h => h.trans incl)
  have charge3 : u*|p*a-b| ≤ pmax*b₀+within := by
    have ab : |p*a-b| ≤ b₀ := by
      apply abs_le.mpr
      constructor <;> linarith [mul_nonneg pnn (ha.1.trans ha.2.1),show 0 ≤ b from
        sum_nonneg fun _ _ => cubeCond_nonneg B odds nn _ _,pa,lb]
    refine (mul_le_mul ha.2.1 ab (abs_nonneg _) (ha.1.trans ha.2.1)).trans ?_
    refine (mul_le_mul_of_nonneg_right la b₀nn).trans ?_
    exact repeated_neighbors_le J m (pair i) (triple i) pmax maximal
      (fun j _ => oddsProbability_nonneg B odds nn (fun S => E i S ∧ E j S))
      (fun j _ k _ => by
        refine (oddsProbability_extend_product B odds nn (support j) (fun S => E i S ∧ E k S)
          (fun _ _ incl _ h => ⟨h.1.trans incl,h.2.trans incl⟩)).trans_eq ?_
        exact oddsProbability_congr B odds (fun _ _ => by unfold E; tauto))
  have charge4 : p*|a-a₀| ≤ across := by
    unfold a a₀
    rw [← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) pnn).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_left (cubeCond_avoid_drop B (support j) odds nn support N (sub j) pos)
      pnn).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun k _ => extend (fun S => E j S ∧ E k S)
      (fun _ _ incl _ h => ⟨h.1.trans incl,h.2.trans incl⟩)
  have charge5 : |b-b₀| ≤ across := by
    unfold b b₀
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have eq (S : Finset X) : support i ∪ support j ⊆ S ↔ E i S ∧ E j S := union_subset_iff
    have same (k : I) (hk : k ∈ N) :
        Disjoint (support k) (support i ∪ support j) ↔ Disjoint (support k) (support j) := by
      rw [disjoint_union_right]
      exact and_iff_right (dis k hk)
    have filt : N.filter (fun k => ¬ Disjoint (support k) (support i ∪ support j)) =
        N.filter (fun k => ¬ Disjoint (support k) (support j)) := by
      ext k
      simp only [mem_filter]
      exact and_congr_right (fun hk => not_congr (same k hk))
    have hc := cubeCond_avoid_drop B (support i ∪ support j) odds nn support N (union_subset (sub i) (sub j)) pos
    rw [filt,show (fun S => support i ∪ support j ⊆ S) = (fun S => E i S ∧ E j S) from funext (fun S => propext (eq S))] at hc
    refine hc.trans_eq (sum_congr rfl fun k _ => oddsProbability_congr B odds (fun S _ => ?_))
    change ((support i ∪ support j ⊆ S) ∧ E k S) ↔ E i S ∧ E j S ∧ E k S
    rw [eq S,and_assoc]
  have calc_h : h = (p-v)/(1-u) := by
    have e := cubeAvoid_hazard_ratio_weighted B (support i) odds support N J (sub i) nn dis pos
    unfold h cubeCond
    rw [oddsProbability_congr B odds (Q:=fun S => support i ⊆ S ∧ cubeAvoid support (N ∪ J) S)
      (fun _ _ => and_comm)]
    exact e
  rw [calc_h,sum_sub_distrib,← mul_sum]
  have err := tagHazard_weighted_error pnn ha.1 ha.2.1 hb.2.1 (la.trans small)
    (a₀:=a₀) (b₀:=b₀)
  exact err.trans (by linarith [charge1,charge2,charge3,charge4,charge5])

end Response.Zigzag.Replica.FibreRepair
