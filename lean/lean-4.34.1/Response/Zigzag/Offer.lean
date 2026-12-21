module

public import Response.Zigzag.Marginal
public import Response.Zigzag.Both
public import Response.Zigzag.Options
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {I Ω : Type} [Fintype I] [Fintype Ω] {P : Palm I Ω}
  {w : Finset I → ℝ} {A : Finset I}

def offer (w : Finset I → ℝ) (A T : Finset I) (i : I) :=
  if i ∈ A then 0 else min (w T) (w (insert i T))

theorem Packing.bid (h : Packing P w) (B : I → Finset I)
    (hb : ∀ i, insert i A ⊆ B i) (i : I) :
    (∑ T ∈ A.powerset, offer w A T i) ≤
      2 * partition w A * min 1 (value w (B i) - value w A) := by
  by_cases he : i ∈ A
  · simp only [offer,he,ite_true,sum_const_zero]
    exact mul_nonneg (by have := h.positive A; positivity)
      (le_min zero_le_one (sub_nonneg.mpr (h.increasing ((subset_insert _ _).trans (hb i)))))
  simp only [offer,he,ite_false]
  apply trunc_log (h.positive A)
    (sum_nonneg fun T _ => le_min (h.nn T) (h.nn _))
  · rw [as_sum]
    exact sum_le_sum fun T _ => min_le_left _ _
  have hu : partition w (insert i A) ≤ partition w (B i) := by
    rw [as_sum,as_sum]
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (hb i)) fun _ _ _ => h.nn _
  rw [add_term w he] at hu
  exact le_trans (add_le_add le_rfl (sum_le_sum fun T _ => min_le_right _ _)) hu

theorem Packing.bid_or_used (h : Packing P w) (B : I → Finset I)
    (hb : ∀ i, insert i A ⊆ B i) (c d : ℝ)
    (ht : ∀ T ∈ A.powerset, d*w T ≤
      (∑ i, offer w A T i)/2 + c*(T.card*w T)) :
    d ≤ (∑ i, min 1 (value w (B i) - value w A)) + c * ∑ i, marginal w A i := by
  have hh := sum_le_sum (s := univ) fun i _ => h.bid B hb i
  rw [sum_comm,← mul_sum] at hh
  have hk := sum_le_sum ht
  simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul,← as_sum w A] at hk
  rw [marginal_sum]
  apply le_of_mul_le_mul_right _ (h.positive A)
  rw [add_mul,mul_assoc c,div_mul_cancel₀ _ (h.positive A).ne']
  linarith
end Response.Zigzag

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

abbrev Weight (n b : ℕ) := Graph n → Finset (Label n b) → ℝ
def totalLog (w : Weight n b) (G : Graph n) := value (w G) (seen G b)

theorem two_way (w : Weight n b)
    (hp : ∀ G, Packing (cand n b) (w G))
    (hw : ∀ G (i : Label n b) T, w G T ≤ w (plant G i) T)
    (A : Finset (Graph n)) {z h d : ℝ} (hh : 0 ≤ h)
    (ht : ∀ G ∈ A, ∀ T ∈ (seen G b).powerset, d*w G T ≤
      (∑ i, offer (w G) (seen G b) T i)/2 +
      ((2:ℝ)^(b.choose 2)-1)*(T.card*w G T)) :
    (hits (totalLog w) A z h).card * d ≤ 2 * (2:ℝ)^(b.choose 2) * (h+2) *
      ∑ G : Graph n, |(count b G:ℝ) - expected n b| := by
  have hsub (G : Graph n) (i : Label n b) :
      seen G b ⊆ seen (plant G i) b := (subset_insert _ _).trans (seen_plant _ _)
  have hm (G : Graph n) (i : Label n b) :
      value (w G) (seen (plant G i) b) ≤ totalLog w (plant G i) := by
    apply log_le_log ((hp G).positive _)
    rw [as_sum,as_sum]
    exact sum_le_sum fun T _ => hw G i T
  have hu (G : Graph n) (i : Label n b) :
      totalLog w G ≤ totalLog w (plant G i) := ((hp G).increasing (hsub _ _)).trans (hm G i)
  refine two_sides _ _ hh (fun i G => marginal (w G) (seen G b) i) hu
    (fun i G => (hp G).mass_nn _ _) ?_ ?_ ?_
  · intro i G hf
    exact absent _ (by simpa [seen,cand,labels,family] using hf)
  · intro G i
    by_cases hx : Disjoint G.val (inside i.val)
    · have he : plant G i = G := Subtype.ext (sdiff_eq_self_of_disjoint hx)
      simp [he]
    have hi : i ∉ seen G b := by simpa [seen,cand,labels,family] using hx
    apply le_trans (sub_le_self _ ((hp G).mass_nn _ _))
    exact (hp G).after (hp _) (hw G i) (hsub G i) hi
  intro G hG
  apply ((hp G).bid_or_used (fun i => seen (plant G i) b) (by
    intro i
    have hi := seen_plant G i
    simp only [insert_subset_iff] at hi ⊢
    exact hi) _ _ (ht G hG)).trans
  apply add_le_add _ le_rfl
  exact sum_le_sum fun i _ => min_le_min le_rfl (sub_le_sub (hm G i) le_rfl)
end Response.Zigzag
#print axioms Response.Zigzag.two_way
