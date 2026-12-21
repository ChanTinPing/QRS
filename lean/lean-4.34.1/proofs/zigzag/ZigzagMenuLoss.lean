module

public import ZigzagMenuCollisions
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Residue
variable {n a : ℕ}

def loss (a : ℕ) (G : Graph n) := ((seen G a \ clean G a).card:ℝ)

theorem loss_generic {I : Type} [Fintype I] [DecidableEq I] (A B : Finset I)
    (R : I → Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i ∈ A, p i = 1)
    (hc : ∀ i ∈ A, (∀ j ∈ R i, j ∉ A) → i ∈ B) :
    ((A \ B).card:ℝ) ≤ ∑ i, ∑ j ∈ R i, p i * p j := by
  rw [← mul_one ((A \ B).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (f:=fun i => ∑ j ∈ R i, p i * p j) (subset_univ (A \ B))
    (fun i _ _ => sum_nonneg fun j _ => mul_nonneg (hp i) (hp j)))
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  have ht : ¬ ∀ j ∈ R i, j ∉ A := fun h => hb (hc i ha h)
  push Not at ht
  obtain ⟨j,hj,he⟩ := ht
  refine le_trans ?_ (single_le_sum (f:=fun j => p i * p j) (fun j _ => mul_nonneg (hp i) (hp j)) hj)
  rw [hu i ha,hu j he,one_mul]

theorem loss_le (a : ℕ) (G : Graph n) :
    loss a G ≤ ∑ s : Label n a, ∑ t ∈ contacts s,
      miss (inside s.val) G * miss (inside t.val) G := by
  apply loss_generic (seen G a) (clean G a) contacts (fun s => miss (inside s.val) G)
  · intro i
    unfold miss;split <;> norm_num
  · intro i hi
    have hh : Disjoint G.val (inside i.val) := (mem_filter.mp hi).2
    rw [miss,ite_eq_left hh]
  intro i hi hc
  exact mem_filter.mpr ⟨hi,hc⟩

theorem loss_total (g : Cover.Good n a) (he : expected n (a+1) ≤ expected n a)
    (hn : 0 < n) (ha : a+a ≤ n) :
    ∑ G : Graph n, loss a G ≤ Fintype.card (Graph n) * (expected n a * contactCost n a) := by
  let D := (2:ℝ)^(a.choose 2)
  have hd : 0 < D := by unfold D;positivity
  have hh (s t : Label n a) :
      ∑ G : Graph n, miss (inside s.val) G * miss (inside t.val) G =
        Fintype.card (Graph n) / D * Hazard.plain s t := by
    apply mul_left_cancel₀ (pow_pos hd 2).ne'
    rw [show D^2 * ∑ G : Graph n, miss (inside s.val) G * miss (inside t.val) G = _
      from Zigzag.joint s t,Hazard.plain]
    unfold D
    field_simp
  refine le_trans (sum_le_sum (fun G _ => loss_le a G)) ?_
  rw [sum_comm]
  have row (s : Label n a) :
      (∑ G : Graph n, ∑ t ∈ contacts s, miss (inside s.val) G * miss (inside t.val) G) ≤
        Fintype.card (Graph n) / D * contactCost n a := by
    rw [sum_comm]
    simp only [hh,← mul_sum]
    exact mul_le_mul_of_nonneg_left (contact_bound g he hn ha s) (by positivity)
  refine le_trans (sum_le_sum fun s _ => row s) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Zigzag.size,expected]
  unfold D
  exact le_of_eq (by ring)

#print axioms loss_total
end Response.Zigzag.Replica.MenuAnchor
