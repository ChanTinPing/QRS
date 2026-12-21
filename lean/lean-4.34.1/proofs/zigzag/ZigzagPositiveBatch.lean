module

public import ZigzagPositiveRoot
public import ZigzagPositiveProfile
@[expose] public section

/-! Extract a family of actual disjoint pairs of matchings, all with the
same sizes, from the pruned two-size partition function. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Residue
open Tilt
variable {n b m k : ℕ} {G : Graph n}

abbrev Selection (n b : ℕ) := Finset (Label n b) × Finset (Label n (b+1))

def menu (G : Graph n) (b m : ℕ) : Finset (Selection n b) :=
  ((Large.robust G b).powerset ×ˢ (seen G (b+1)).powerset).filter
    (fun P => allowed m P.1 P.2)

def counts (P : Selection n b) := (P.1.card,P.2.card)

def batch (G : Graph n) (b m : ℕ) (q : ℕ × ℕ) :=
  @Finset.filter _ (fun P => counts P = q) (fun _ => Classical.propDecidable _) (menu G b m)

def baseMass (n b k : ℕ) (q : ℕ × ℕ) :=
  termWeight (remnant n b q.2) b ((k:ℝ)-q.2) q.1

theorem menu_sum :
    partition (mix b k m G) (Large.robust G b) =
      ∑ P ∈ menu G b m, baseMass n b k (counts P) := by
  rw [menu,sum_filter,sum_product,as_sum]
  apply sum_congr rfl
  intro T _
  unfold mix
  apply sum_congr rfl
  intro U _
  by_cases h : allowed m T U
  · simp [fixed,h,baseMass,counts]
  simp [fixed,h]

theorem mem_menu {P : Selection n b} (hp : P ∈ menu G b m) :
    P.1 ⊆ Large.robust G b ∧ P.2 ⊆ seen G (b+1) ∧ allowed m P.1 P.2 := by
  simpa only [menu,mem_filter,mem_product,mem_powerset,and_assoc] using hp

theorem menu_range (hk : narrow n b k) (hm : 20*m*(b+1) ≤ n)
    {P : Selection n b} (hp : P ∈ menu G b m) :
    counts P ∈ range k ×ˢ range k := by
  have he := (sizes hk hm (mem_menu hp).2.2).2.1
  simp only [counts,mem_product,mem_range]
  omega

theorem mem_batch {q : ℕ × ℕ} {P : Selection n b} :
    P ∈ batch G b m q ↔ P ∈ menu G b m ∧ counts P = q := by
  simp only [batch,mem_filter]

theorem batch_sum (q : ℕ × ℕ) :
    ∑ P ∈ batch G b m q, baseMass n b k (counts P) =
      (batch G b m q).card * baseMass n b k q := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun P hP => congrArg _ (mem_batch.mp hP).2

theorem heavy_batch (hk : narrow n b k) (hm : 20*m*(b+1) ≤ n) {w : ℝ}
    (hw : w < value (mix b k m G) (Large.robust G b)) :
    ∃ q : ℕ × ℕ, (batch G b m q).Nonempty ∧
      exp w / (k:ℝ)^2 ≤ (batch G b m q).card * baseMass n b k q := by
  have hpos : 0 < k := by exact_mod_cast hk.1.pos
  have hb : (range k ×ˢ range k).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hpos,mem_range.mpr hpos⟩⟩
  have hsum := (exp_lt_exp.mpr hw)
  rw [value,exp_log ((mix_pack G).positive _),menu_sum] at hsum
  obtain ⟨q,_,h⟩ := Restore.enough_one_type _ _ counts hb
    (fun _ h => menu_range hk hm h) _ hsum
  change _ ≤ ∑ P ∈ batch G b m q, baseMass n b k (counts P) at h
  rw [card_product,card_range,Nat.cast_mul,← sq,batch_sum] at h
  refine ⟨q,?_,h⟩
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul] at h
  exact h.not_gt (by positivity)

#print axioms heavy_batch
end Response.Zigzag.Replica.Residue
