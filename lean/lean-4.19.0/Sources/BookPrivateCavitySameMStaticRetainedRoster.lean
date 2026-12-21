module

public import BookPrivateCavitySameMStaticActualCoverMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {G E T : Type*} [Fintype G] [Fintype E] [DecidableEq E]

/-- Transfer cardinality of a true witness roster to expected masked cover cardinality.
Each witness can have its own required edges; no simultaneous unmasking is asserted. -/
theorem retained_roster_card_expectation (weight : G→ℝ) (hW : ∀ g,0≤weight g)
    (orig : G→Finset T) (maskedCover : G→(E→Bool)→Finset T)
    (good : G→(E→Bool)→Bool) (q ε : ℝ) (hq : 0≤q) (hq' : q≤1)
    (hGood : ∀ g,weightedTest (maskWeight q) (fun b=> !(good g b))≤ε)
    (edges : G→T→Finset E)
    (hSmall : ∀ g t,t∈orig g→((edges g t).card:ℝ)*q+ε≤1/2)
    (hCover : ∀ g t,t∈orig g→∀ b,good g b=true→(∀ e∈edges g t,b e=false)→t∈maskedCover g b) :
    (∑ g,weight g*((orig g).card:ℝ)) ≤
      2*(∑ g,weight g*(∑ b : E→Bool,maskWeight q b*((maskedCover g b).card:ℝ))) := by
  classical
  let ok (g : G) (t : T) (b : E→Bool) :=
    good g b && !(decide (∃ e∈edges g t,b e=true))
  have hr := good_exterior_retain_half weight (fun _=>maskWeight q) orig (fun _ _=> (1:ℝ)) edges
    (fun e b=>b e) good q ε hW (fun _=>maskWeight_nonneg q hq hq') (fun _=>maskWeight_total q)
    (fun _ _ _=>zero_le_one) (fun _ _ _ e _=>(exact_mask_site_weight q e).le) hGood hSmall
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _=>?_ ) (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (hW g)
  change (∑ t∈orig g,weightedTest (maskWeight q) (ok g t))≤_
  unfold weightedTest
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  have hSub : ((orig g).filter (fun t=>ok g t b=true))⊆maskedCover g b := by
    intro t ht
    obtain ⟨hT,ht⟩ := Finset.mem_filter.mp ht
    simp only [ok,Bool.and_eq_true] at ht
    obtain ⟨hG,hB⟩ := ht
    apply hCover g t hT b hG
    intro e he
    by_contra hE
    have hBad : b e=true := Bool.eq_true_of_not_eq_false hE
    have hh : (decide (∃ e∈edges g t,b e=true))=true :=
      decide_eq_true ⟨e,he,hBad⟩
    simp [hh] at hB
  have hCard := Finset.card_le_card hSub
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) (maskWeight_nonneg q hq hq' b)

end JSP960.BookPrivateCavity.SameM
