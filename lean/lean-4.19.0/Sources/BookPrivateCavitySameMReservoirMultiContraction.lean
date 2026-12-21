module

public import BookPrivateCavitySameMReservoirContraction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

def replaceOn (z w : E→ℂ) (P : Finset E) (x : E) : ℂ := if x∈P then w x else z x

omit [DecidableEq K] in
theorem replaceOn_insert (z w : E→ℂ) (P : Finset E) (v : E) :
    replaceOn z w (insert v P)=Function.update (replaceOn z w P) v (w v) := by
  funext x
  by_cases h : x=v
  · subst x
    simp [replaceOn]
  · simp [replaceOn,h,Function.update_of_ne h]

theorem reservoir_replaceOn_contract (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z w : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (hz : ∀ x,‖z x‖≤a) (hw : ∀ x,‖w x‖≤a)
    (P : Finset E) (hP : P⊆L) (hFeas : ∀ x∈P,Compatible A C {x})
    (hcontr : ∀ x∈P, ‖1+w x‖≤(1-a/4)*‖1+z x‖) :
    ‖partition L A C (replaceOn z w P)/partition L A C z‖≤(1-a/8)^P.card := by
  have ha': a≤1/256 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have hPos : 0≤1-a/8 := by linarith
  have hnz (q : E→ℂ) (hq : ∀ x,‖q x‖≤a) : partition L A C q≠0 :=
    (reservoir_complex_zero_free Δ L A C q a ha hA (by linarith) hq).1
  induction P using Finset.induction_on with
  | empty =>
      have h0 : replaceOn z w ∅=z := by funext i; simp [replaceOn]
      rw [h0,div_self (hnz _ hz)]
      simp
  | insert v P hv ih =>
      let z' := replaceOn z w P
      have hz' (x : E) : ‖z' x‖≤a := by
        unfold z'
        unfold replaceOn
        split
        · exact hw x
        · exact hz x
      have hv' : z' v=z v := by simp [z',replaceOn,hv]
      have hPv : v∈insert v P := Finset.mem_insert_self _ _
      have hC : ‖1+w v‖≤(1-a/4)*‖1+z' v‖ := by rw [hv']; exact hcontr v hPv
      have h1 := reservoir_coordinate_contract Δ L A C z' a ha hA hsmall hz' v (hP hPv)
        (hFeas v hPv) (w v) (hw v) hC
      have h2 := ih (fun x hx => hP (Finset.mem_insert_of_mem hx))
        (fun x hx => hFeas x (Finset.mem_insert_of_mem hx))
        (fun x hx => hcontr x (Finset.mem_insert_of_mem hx))
      have he : partition L A C (replaceOn z w (insert v P))/partition L A C z =
          (partition L A C (Function.update z' v (w v))/partition L A C z')*
          (partition L A C z'/partition L A C z) := by
        rw [replaceOn_insert]
        field_simp [hnz _ hz',hnz _ hz]
        rfl
      rw [he,norm_mul,Finset.card_insert_of_not_mem hv,pow_succ,mul_comm]
      exact mul_le_mul h2 h1 (norm_nonneg _) (pow_nonneg hPos _)

omit [DecidableEq K] in
theorem partition_norm_le_real_activity (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hz : ∀ x∈L,‖z x‖=a) :
    ‖partition L A C z‖≤ ‖partition L A C (fun _ => (a:ℂ))‖ := by
  unfold partition
  apply (norm_sum_le _ _).trans
  let R : ℝ := ∑ S∈L.powerset, if Compatible A C S then ∏ _∈S,a else 0
  have hR : 0≤R := by
    unfold R
    refine Finset.sum_nonneg fun S _ => ?_
    split
    · exact Finset.prod_nonneg (fun _ _ => ha)
    · exact le_rfl
  have hC : (∑ S∈L.powerset, if Compatible A C S then ∏ _∈S,(a:ℂ) else 0)=(R:ℂ) := by
    unfold R
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split
    · rw [Complex.ofReal_prod]
    · simp
  rw [hC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
  unfold R
  refine Finset.sum_le_sum fun S hS => ?_
  by_cases hh : Compatible A C S
  · rw [if_pos hh,if_pos hh,norm_prod]
    exact le_of_eq (Finset.prod_congr rfl (fun x hx => hz x ((Finset.mem_powerset.mp hS) hx)))
  · simp [hh]

end JSP960.BookPrivateCavity.SameM.Reservoir
