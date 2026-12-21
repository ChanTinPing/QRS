module

public import Response.Zigzag.Match
public import Response.Zigzag.Unit
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b s : ℕ}

def holes (T : Finset (Label n b)) := T.biUnion (fun i => inside i.val)

theorem holes_pairs (T : Finset (Label n b)) : holes T ⊆ ER.pairs n := by
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact inside_subset _ hi

theorem holes_card {T : Finset (Label n b)} (h : apart T) :
    (holes T).card = T.card * b.choose 2 := by
  rw [holes,card_biUnion]
  · have he (i : Label n b) : (inside i.val).card = b.choose 2 := by
      rw [inside_size,(mem_powersetCard.mp i.property).2]
    simp [he]
  intro i hi j hj hn
  apply disjoint_left.mpr
  intro e h₁ h₂
  exact disjoint_left.mp (h i hi j hj hn)
    (mem_product.mp (mem_filter.mp h₁).1).1 (mem_product.mp (mem_filter.mp h₂).1).1

theorem alive (T : Finset (Label n b)) (G : Graph n) :
    T ⊆ seen G b ↔ Disjoint G.val (holes T) := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro e he hh
    obtain ⟨i,hi,he'⟩ := mem_biUnion.mp hh
    exact disjoint_left.mp (mem_filter.mp (h hi)).2 he he'
  intro h i hi
  exact mem_filter.mpr ⟨mem_univ _,h.mono_right
    (fun e he => mem_biUnion.mpr ⟨i,hi,he⟩)⟩

def accident (n b s : ℕ) := univ.filter fun G : Graph n =>
  ∃ T ∈ mats n b s, T ⊆ seen G b

def annealed (n b s : ℕ) := ((mats n b s).card:ℝ) / (2^(b.choose 2):ℝ)^s

theorem mats_prob (n b s : ℕ) : fraction (accident n b s) ≤ annealed n b s := by
  have h (G : Graph n) : (if G ∈ accident n b s then (1:ℝ) else 0) ≤
      ∑ T ∈ mats n b s, miss (holes T) G := by
    have hn (T : Finset (Label n b)) (_ : T ∈ mats n b s) : 0 ≤ miss (holes T) G := by
      unfold miss; split <;> norm_num
    split
    · rename_i he
      obtain ⟨T,hT,ha⟩ := (mem_filter.mp he).2
      exact le_trans (by rw [miss,ite_eq_left ((alive _ _).mp ha)]) (single_le_sum hn hT)
    exact sum_nonneg hn
  have hx := sum_le_sum (s := univ) fun G _ => h G
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,sum_comm] at hx
  have h2 (T) (hT : T ∈ mats n b s) : ∑ G : Graph n, miss (holes T) G =
      Fintype.card (Graph n) / (2^(b.choose 2):ℝ)^s := by
    obtain ⟨he,ha⟩ := mem_mats.mp hT
    rw [mass_miss (holes_pairs T),holes_card ha,he,Nat.mul_comm s,pow_mul]
  rw [sum_congr rfl h2,sum_const,nsmul_eq_mul] at hx
  unfold fraction annealed
  rw [div_le_iff₀ (by positivity)]
  exact hx.trans_eq (by ring)
end Response.Zigzag
