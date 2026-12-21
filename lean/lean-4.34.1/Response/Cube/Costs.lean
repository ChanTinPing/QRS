module

public import Response.Cube.Abort
public import Mathlib.Tactic.GCongr
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ}

def rowCost (d t h : ℕ) (τ : ℝ) : ℝ :=
  (d * ((h:ℝ) * 3 * τ^4) + (h:ℝ) * ((h + (1:ℝ)) * 3) * τ^3) +
  (((h:ℝ) + 1 + h*(h*4)) * (2*τ) + t * (2*τ^3))

/-- Data along a single realized row. K k and C k are the true
observations immediately before proposal k. Z dominates all positive
sets in this scan and need not be the same across branches. -/
structure Scan (S : Sampling d) (o : Vertex d) (I : Finset (Fin d)) (i j : Fin d)
    (Q : Pairs d) where
  x : Vertex d
  a : Fin d
  insideRow : inside o x I i j a
  good : Finset (Fin d)
  bad : Finset (Fin d)
  proper : a ∉ good ∪ bad
  Z : Finset (Edge d)
  K : Fin d → Finset (Edge d)
  C : Fin d → Finset (Finset (Edge d))
  ρ : ∀ k, Ranking (K k)
  grow : ∀ k ∈ good ∪ bad, K k ⊆ Z
  pos : ∀ k ∈ good ∪ bad, 0 < mass S (transcript (K k) (ρ k) (C k))
  record : ∀ k ∈ good, Recorded o I (K k) Q (C k)
  block : ∀ k ∈ good, internal o I i j x a k
  once : ∀ k ∈ good, unseen x a k (C k)
  unknown : ∀ k ∈ good, Disjoint (children x a k) (K k)
  abort : ∀ k ∈ bad, ¬internal o I i j x a k ∨
    ¬Disjoint (children x a k) (K k) ∨ extra x a k (K k)
  incomplete : ∀ k ∈ bad, ¬children x a k ⊆ K k

variable {S : Sampling d} {o : Vertex d} {I : Finset (Fin d)} {i j : Fin d}
    {Q : Pairs d} {τ : ℝ}

def Scan.realCost (s : Scan S o I i j Q) (τ : ℝ) :=
  (∑ k ∈ s.good, |rate S (transcript (s.K k) (s.ρ k) (s.C k)) (children s.x s.a k) - τ^3|) +
  (∑ k ∈ s.bad, (rate S (transcript (s.K k) (s.ρ k) (s.C k)) (children s.x s.a k) + τ^3))

theorem row_bound (ht : 0 < τ) (hu : τ ≤ 1) (hi : i ∈ I) (hj : j ∈ I)
    (hQ : eligible I Q) (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    (s : Scan (clockSampling d τ ht.le hu) o I i j Q)
    {h : ℕ} (localCap : (s.Z.filter (hits o I i j)).card ≤ h) :
    s.realCost τ ≤ rowCost d I.card h τ := by
  have g := real_scan_error ht hu hi hj hQ fresh s.x s.a s.good
    (fun h => s.proper (mem_union.mpr (.inl h))) s.Z s.K s.C s.ρ
    (fun k hk => s.grow k (mem_union.mpr (.inl hk))) s.record s.block s.once s.unknown
    (fun k hk => s.pos k (mem_union.mpr (.inl hk)))
  have b := abort_sum ht hu hi hj s.insideRow s.bad
    (fun h => s.proper (mem_union.mpr (.inr h))) s.Z s.K s.C s.ρ
    (fun k hk => s.grow k (mem_union.mpr (.inr hk))) s.abort s.incomplete
    (fun k hk => s.pos k (mem_union.mpr (.inr hk)))
  have count : ((rows s.Z).filter fun t => hits o I i j (side t.1 t.2)).card ≤ h := by
    have sub : ((rows s.Z).filter fun t => hits o I i j (side t.1 t.2)) ⊆
        rows (s.Z.filter (hits o I i j)) := by
      intro t ht
      obtain ⟨hr,hh⟩ := mem_filter.mp ht
      obtain ⟨e,he,rfl⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,by simpa [edge_base] using hh⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans localCap)
  have size : s.good.card ≤ d := by simpa using card_le_univ s.good
  apply (add_le_add g b).trans
  unfold rowCost
  gcongr

theorem local_growth {K Z : Finset (Edge d)} {B H : ℕ}
    (ci : charge (charges o I K) i ≤ H) (cj : charge (charges o I K) j ≤ H)
    (grow : (Z \ K).card ≤ B) : (Z.filter (hits o I i j)).card ≤ 2*H+B := by
  let f := fun e : K => e.val
  let A := fun k => univ.filter fun e : K => k ∈ charges o I K e
  have sub : Z.filter (hits o I i j) ⊆ (A i ∪ A j).image f ∪ (Z \ K) := by
    intro e he
    obtain ⟨hz,hh⟩ := mem_filter.mp he
    by_cases h : e ∈ K
    · refine mem_union.mpr (.inl (mem_image.mpr ⟨⟨e,h⟩,mem_union.mpr ?_,rfl⟩))
      exact hh.imp (fun a => mem_filter.mpr ⟨mem_univ _,a⟩)
        (fun a => mem_filter.mpr ⟨mem_univ _,a⟩)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hz,h⟩))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add ci cj))) grow))

theorem trial_bound (ht : 0 < τ) (hu : τ ≤ 1) (hi : i ∈ I) (hj : j ∈ I)
    (hQ : eligible I Q) (fresh : ({i,j} : Finset (Fin d)) ∉ Q)
    {K : Finset (Edge d)} {B H : ℕ}
    (ci : charge (charges o I K) i ≤ H) (cj : charge (charges o I K) j ≤ H)
    {n : ℕ} (cap : n ≤ B) (log : Fin n → Scan (clockSampling d τ ht.le hu) o I i j Q)
    (growth : ∀ k, ((log k).Z \ K).card ≤ B) :
    ∑ k, (log k).realCost τ ≤ B * rowCost d I.card (2*H+B) τ := by
  calc
    _ ≤ ∑ _k : Fin n, rowCost d I.card (2*H+B) τ := by
      apply sum_le_sum
      intro k _
      exact row_bound ht hu hi hj hQ fresh _ (local_growth ci cj (growth k))
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by unfold rowCost; positivity)

end Response.Cube
