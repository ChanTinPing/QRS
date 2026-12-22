module

public import BookPrivateCavitySameMColorParity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def oddComponents (l r : I→ℕ) : Finset I := Finset.univ.filter (fun i => (l i+r i)%2=1)

def rootDegreeAfterFlip (l r : I→ℕ) (s : I→Bool) : ℕ := ∑ i, if s i then l i else r i

theorem neg_one_pow_mod_two (k : ℕ) : (-1:ℝ)^k = if k%2=1 then -1 else 1 := by
  have h := Nat.mod_add_div k 2
  conv_lhs => rw [←h]
  rw [pow_add,pow_mul]
  norm_num
  have hk : k%2=0 ∨ k%2=1 := by omega
  rcases hk with hk|hk <;> simp [hk]

theorem opposite_powers (a b : ℕ) :
    (-1:ℝ)^b=(-1:ℝ)^a*((-1:ℝ)^(a+b)) := by
  rw [pow_add,←mul_assoc,←pow_add,show a+a=2*a by omega,pow_mul]
  norm_num

omit [DecidableEq I] in
theorem rootDegreeAfterFlip_sign (l r : I→ℕ) (s : I→Bool) :
    (-1:ℝ)^(rootDegreeAfterFlip l r s)=(-1:ℝ)^(∑ i,l i)*colorChar (oddComponents l r) s := by
  have hp (i : I) : (-1:ℝ)^(if s i then l i else r i) =
      (-1:ℝ)^(l i)*(if (l i+r i)%2=1 then boolSign (s i) else 1) := by
    cases h : s i
    · rw [_root_.ite_eq_right (by simp),opposite_powers (l i) (r i),neg_one_pow_mod_two (l i+r i)]
      split <;> simp [boolSign, *]
    · simp [boolSign]
  unfold rootDegreeAfterFlip oddComponents colorChar
  rw [Finset.prod_filter]
  simp_rw [←Finset.prod_pow_eq_pow_sum,hp,Finset.prod_mul_distrib]

omit [DecidableEq I] in
theorem rootDegreeAfterFlip_total (l r : I→ℕ) (s : I→Bool) :
    rootDegreeAfterFlip l r s + rootDegreeAfterFlip r l s = ∑ i, (l i+r i) := by
  unfold rootDegreeAfterFlip
  rw [←Finset.sum_add_distrib (s:=(Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s i <;> simp [Nat.add_comm]

omit [DecidableEq I] in
theorem rootDegreeAfterFlip_parities (l r : I→ℕ) (s : I→Bool)
    (k₁ k₂ : ℕ) (b : Bool) :
    (((-1:ℝ)^(k₁+rootDegreeAfterFlip l r s)=(-1:ℝ)^(k₁+(∑ i,l i))*boolSign b) ∧
      ((-1:ℝ)^(k₂+rootDegreeAfterFlip r l s)=(-1:ℝ)^(k₂+(∑ i,r i))*boolSign b))
         ↔ colorChar (oddComponents l r) s=boolSign b := by
  have hswap : oddComponents r l=oddComponents l r := by
    unfold oddComponents
    simp_rw [Nat.add_comm (r _) (l _)]
  rw [pow_add,pow_add,pow_add,pow_add,rootDegreeAfterFlip_sign l r s,
    rootDegreeAfterFlip_sign r l s,hswap,←mul_assoc,←mul_assoc]
  constructor
  · intro h
    apply mul_left_cancel₀ (a:=(-1:ℝ)^k₁*((-1:ℝ)^(∑ i,l i))) (by positivity)
    simpa [mul_assoc] using h.1
  · intro h
    rw [h]
    exact ⟨by ring,by ring⟩

end JSP960.BookPrivateCavity.SameM
