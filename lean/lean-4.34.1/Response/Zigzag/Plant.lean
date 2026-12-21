module

public import Response.Zigzag.Model
public import Response.Zigzag.Erase
public import Mathlib.Data.Finset.Prod
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag

abbrev Label (n b : ℕ) := ↥(powersetCard b (univ : Finset (Fin n)))
variable {n b : ℕ}

theorem size (n b : ℕ) : Fintype.card (Label n b) = n.choose b := by
  rw [Fintype.card_coe,card_powersetCard]
  simp

def inside (s : Finset (Fin n)) := (s ×ˢ s).filter fun e => e.1 < e.2

theorem inside_size (s : Finset (Fin n)) : (inside s).card = s.card.choose 2 :=
  card_product_filter_lt

theorem inside_subset (s : Finset (Fin n)) : inside s ⊆ ER.pairs n :=
  fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩

def plant (G : Graph n) (s : Label n b) : Graph n :=
  ⟨G.val \ inside s.val,mem_powerset.mpr
    (sdiff_subset.trans (mem_powerset.mp G.property))⟩

def count (b : ℕ) (G : Graph n) :=
  (univ.filter (fun s : Label n b => Disjoint G.val (inside s.val))).card

theorem graph_sum (p : ER.Edges n → ℝ) :
    ∑ G : Graph n, p G.val = ∑ G ∈ (ER.pairs n).powerset, p G := by
  exact sum_attach _ p

theorem law (s : Label n b) (f : Graph n → ℝ) :
    ∑ G, f (plant G s) = 2^(b.choose 2) *
      ∑ G : Graph n, if Disjoint G.val (inside s.val) then f G else 0 := by
  let p (H : ER.Edges n) := if h : H ∈ (ER.pairs n).powerset then f ⟨H,h⟩ else 0
  have h := density p (inside_subset s.val)
  rw [inside_size,(mem_powersetCard.mp s.property).2,← graph_sum,← graph_sum] at h
  have ha (G : Graph n) : p G.val = f G := by unfold p; rw [dite_eq_left G.property]
  have hb (G : Graph n) : p (G.val \ inside s.val) = f (plant G s) := ha (plant G s)
  simp only [hb,ha] at h
  exact h

theorem summed (b : ℕ) (f : Graph n → ℝ) :
    ∑ G, ∑ s : Label n b, f (plant G s) =
    2^(b.choose 2) * ∑ G, (count b G:ℝ) * f G := by
  rw [sum_comm]
  simp_rw [law]
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro G _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem density_ratio (b : ℕ) (f : Graph n → ℝ) :
    ∑ G, ∑ s : Label n b, (f (plant G s) - f G) =
    2^(b.choose 2) * ∑ G, ((count b G:ℝ) - expected n b) * f G := by
  simp only [sum_sub_distrib,sum_const,card_univ,size,nsmul_eq_mul,summed]
  simp only [sub_mul,sum_sub_distrib,← mul_sum,mul_sub,expected]
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
end Response.Zigzag
