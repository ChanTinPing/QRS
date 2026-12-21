module

public import Response.Zigzag.Joint
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

def excess (s : Label n b) (G : Graph n) : ℝ :=
  2^(b.choose 2) * miss (inside s.val) G - 1

theorem excess_sum (b : ℕ) (G : Graph n) :
    2^(b.choose 2) * ((count b G:ℝ)-expected n b) = ∑ s : Label n b, excess s G := by
  simp only [excess,sum_sub_distrib,← mul_sum,← miss_sum,sum_const,card_univ,
    size,nsmul_eq_mul,mul_one,mul_sub,expected]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem one (s : Label n b) :
    (2:ℝ)^(b.choose 2) * ∑ G : Graph n, miss (inside s.val) G = Fintype.card (Graph n) := by
  rw [mass_miss (inside_subset s.val),inside_size,(mem_powersetCard.mp s.property).2,
    mul_div_cancel₀ _ (by positivity)]

def overlap (s t : Label n b) : ℝ := 2^((s.val ∩ t.val).card.choose 2) - 1

theorem covariance (s t : Label n b) : ∑ G, excess s G * excess t G =
    Fintype.card (Graph n) * overlap s t := by
  let w : ℝ := 2^(b.choose 2)
  have he (G : Graph n) : excess s G * excess t G =
      w^2 * (miss (inside s.val) G * miss (inside t.val) G) -
      w * miss (inside s.val) G - w * miss (inside t.val) G + 1 := by
    unfold w excess; ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,w,joint,one,
    sum_const,card_univ,nsmul_eq_mul,overlap]
  ring

theorem variance (n b : ℕ) :
    ∑ G : Graph n, (2^(b.choose 2) * ((count b G:ℝ)-expected n b))^2 =
      Fintype.card (Graph n) * ∑ s : Label n b, ∑ t : Label n b, overlap s t := by
  simp only [excess_sum,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simpa only [mul_comm] using covariance s t
end Response.Zigzag
