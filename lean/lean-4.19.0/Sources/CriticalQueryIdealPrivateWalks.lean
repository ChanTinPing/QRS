module

public import CriticalQueryTrueRankHits
@[expose] public section

/-! Two protected walks advance only at deterministic designated reveals.
Their ideal endpoint law remains the product of the corresponding
one-walk laws, even with arbitrary interleaved identity steps. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

def advanceLaw [DecidableEq B] (P : FiniteLaw A) (Q : A→FiniteLaw B) : FiniteLaw B :=
  mapLaw (join P Q) Prod.snd

theorem advanceLaw_mass [DecidableEq B] (P : FiniteLaw A) (Q : A→FiniteLaw B) (b : B) :
    (advanceLaw P Q).mass b=∑ a,P.mass a*(Q a).mass b := by
  change (∑ ab : A×B,if ab.2=b then (join P Q).mass ab else 0)=_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have h : (univ : Finset B).filter (fun x=>x=b)={b} := by ext x; simp
  rw [←sum_filter,h,sum_singleton]
  rfl

def independentPair (P : FiniteLaw A) (Q : FiniteLaw B) : FiniteLaw (A×B) :=
  join P (fun _=>Q)

def independentMove (L : A→FiniteLaw A) (R : B→FiniteLaw B) (x : A×B) : FiniteLaw (A×B) :=
  independentPair (L x.1) (R x.2)

theorem independent_advance_pair [DecidableEq A] [DecidableEq B]
    (P : FiniteLaw A) (Q : FiniteLaw B) (L : A→FiniteLaw A) (R : B→FiniteLaw B) :
    advanceLaw (independentPair P Q) (independentMove L R) =
      independentPair (advanceLaw P L) (advanceLaw Q R) := by
  apply eqLaw_of_mass
  funext x
  rw [advanceLaw_mass]
  change (∑ ab : A×B,P.mass ab.1*Q.mass ab.2*((L ab.1).mass x.1*(R ab.2).mass x.2)) =
    (advanceLaw P L).mass x.1*(advanceLaw Q R).mass x.2
  rw [advanceLaw_mass,advanceLaw_mass,Fintype.sum_prod_type,mul_sum]
  calc
    _ = ∑ a,∑ b,(P.mass a*(L a).mass x.1)*(Q.mass b*(R b).mass x.2) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by
      simp only [←mul_sum,←sum_mul]

def privateSchedule [DecidableEq A] (P : FiniteLaw A) : List (A→FiniteLaw A)→FiniteLaw A
  | [] => P
  | Q::rest => privateSchedule (advanceLaw P Q) rest

theorem ideal_two_path_product [DecidableEq A] [DecidableEq B]
    (P : FiniteLaw A) (Q : FiniteLaw B) (steps : List ((A→FiniteLaw A)×(B→FiniteLaw B))) :
    privateSchedule (independentPair P Q) (steps.map (fun s=>independentMove s.1 s.2)) =
      independentPair (privateSchedule P (steps.map Prod.fst)) (privateSchedule Q (steps.map Prod.snd)) := by
  induction steps generalizing P Q with
  | nil => rfl
  | cons s steps ih =>
    simp only [List.map_cons,privateSchedule]
    rw [independent_advance_pair]
    exact ih _ _

theorem bounded_expectation_of_halfMassL1 {Z : Type*} [Fintype Z]
    (P Q : FiniteLaw Z) (f : Z→ℝ) (B E : ℝ) (hB : 0≤B)
    (hf : ∀ x,|f x|≤B) (hE : halfMassL1 P Q≤E) :
    |pathMean P f-pathMean Q f|≤2*B*E := by
  unfold pathMean
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum (s:=(univ : Finset Z)) (fun x _=>show |P.mass x*f x-Q.mass x*f x|≤
      |P.mass x-Q.mass x| * B from by
        rw [←sub_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _))
  apply h.trans
  rw [←sum_mul]
  unfold halfMassL1 at hE
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hE) hB
  linarith only [hh]

#print axioms ideal_two_path_product
end
end JSP960.CriticalQuery.Predictable
