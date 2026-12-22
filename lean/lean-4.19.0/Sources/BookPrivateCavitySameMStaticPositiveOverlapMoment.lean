module


public import BookPrivateCavitySameMStaticExactPositiveCells
public import BookPrivateCavitySameMStaticPositiveOverlapScale
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {U W V : Type*} [Fintype U] [Fintype W] [Fintype V] [DecidableEq W]

set_option maxHeartbeats 400000 in
theorem exactPositiveOverlap_normalized_second_term
    (w : (U↪V)×(W↪V)→ℝ) (hw : ∀ p,0≤w p)
    (C : ℝ) (hC : 0≤C) (e δ : ℕ) (hδ : δ≤1) (hn : 1≤Fintype.card V)
    (hE : 2*((Fintype.card U:ℝ)+(Fintype.card W:ℝ))=(e:ℝ)+10)
    (he : 2*(Fintype.card W-1)+δ≤e)
    (hBound : ∀ c : @ExactPositiveOverlapChart U W, ∀ p : ExactPositiveOverlapCell (V:=V) c,
      c.1.Nonempty → w p.1.1 ≤ C*(1/Real.sqrt (Fintype.card V))^(e-2*(c.1.card-1)-δ)) :
    let n : ℝ := Fintype.card V
    letI : Fintype (@ExactPositiveOverlapChart U W) := Fintype.ofFinite _
    (∑ p : (U↪V)×(W↪V), (if (exactPositiveOverlapChart p.1 p.2).1.Nonempty then w p else 0))/n^5 ≤
      (Fintype.card (@ExactPositiveOverlapChart U W):ℝ)*C*n^(-1/2:ℝ) := by
  classical
  let : Fintype (@ExactPositiveOverlapChart U W) := Fintype.ofFinite _
  let n : ℝ := Fintype.card V
  let Q (c : @ExactPositiveOverlapChart U W) := C*(1/Real.sqrt n)^(e-2*(c.1.card-1)-δ)
  let hq (c : @ExactPositiveOverlapChart U W) : ℝ :=
    if c.1.Nonempty then ((Fintype.card V)^(Fintype.card U+Fintype.card W-c.1.card):ℕ)*Q c else 0
  have hn' : 1≤n := by dsimp [n]; exact_mod_cast hn
  calc
    _ ≤ (∑ c,hq c)/n^5 := div_le_div_of_nonneg_right
      (exactPositiveOverlapCell_weight_sum w hw Q (fun _=>by unfold Q; positivity) hBound) (by positivity)
    _ ≤ ∑ _c : @ExactPositiveOverlapChart U W,C*n^(-1/2:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : c.1.Nonempty
      · have h₁ : 1≤c.1.card := Finset.Nonempty.card_pos hc
        have h₂ : c.1.card≤Fintype.card W := Finset.card_le_univ _
        have h₃ : 2*(c.1.card-1)+δ≤e := by omega
        have h := positiveOverlap_scale n hn' (Fintype.card U+Fintype.card W) e c.1.card δ
          (by push_cast; exact hE) h₁ hδ (by omega) h₃
        simp only [hq,hc,ite_true,Nat.cast_pow]
        change n^(Fintype.card U+Fintype.card W-c.1.card)*Q c/n^5≤_
        unfold Q
        rw [show n^(Fintype.card U+Fintype.card W-c.1.card)*(C*(1/Real.sqrt n)^(e-2*(c.1.card-1)-δ))/n^5=
          C*(n^(Fintype.card U+Fintype.card W-c.1.card)*(1/Real.sqrt n)^(e-2*(c.1.card-1)-δ)/n^5) by ring]
        exact mul_le_mul_of_nonneg_left h hC
      · simp only [hq,hc,ite_false,zero_div]
        positivity
    _ = _ := by simp [n,nsmul_eq_mul,mul_assoc]

end JSP960.BookPrivateCavity.SameM

