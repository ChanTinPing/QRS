module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkEndpointRepeatFactor
public import TrueFourCycleIndependentOffNativeTrueLongRootForkRelativeFiniteEntry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 800000 in
/-- This is the normalized same-host clean count, with the prescribed
closing label excluded from the injectivity predicate. -/
theorem off_long_root_endpoint_clean_relative
    {I : Type*} [Fintype I] [DecidableEq I] (A : I→I→Prop)
    (P : Matrix I I ℝ) (h d C e : ℝ)
    (hh : 0<h) (hd : 0<d) (hC : 0≤C)
    (hP : ∀ x y,P x y=if A x y then h⁻¹ else 0)
    (j : ℕ) (s : I)
    (hEntry : |d*(P^(j+1)) s s-1|≤e)
    (hPair : ∀ b c : Fin (j+1),b<c →
      (∑ w∈univ.filter (fun w : Fin j→I => Fin.cons (α := fun _ : Fin (j+1) => I) s w b=Fin.cons (α := fun _ : Fin (j+1) => I) s w c),
        offLongRootEndpointWordWeight P j s s w)≤C/(d*h)) :
    |((univ.filter (fun w : Fin j→I=>Function.Injective (Fin.cons (α := fun _ : Fin (j+1) => I) s w) ∧
       offLongRootEndpointLive A j s s w)).card:ℝ)/h^j - h/d| ≤
      h/d*(e+((j+1:ℕ):ℝ)^2*C/h) := by
  let W := offLongRootEndpointWordWeight P j s s
  let F (w : Fin j→I) := Function.Injective (Fin.cons (α := fun _ : Fin (j+1) => I) s w)
  let B := ∑ w∈univ.filter (fun w=>¬F w),W w
  let G := ∑ w∈univ.filter F,W w
  have hW (w) : 0≤W w := by
    unfold W
    rw [off_long_root_endpoint_weight_eq_indicator A P h hP]
    split <;> positivity
  have hB0 : 0≤B := Finset.sum_nonneg (fun w _=>hW w)
  have hB : B ≤ ((j+1:ℕ):ℝ)^2*(C/(d*h)) := by
    have hUnion := off_long_root_endpoint_repeat_union j s W hW (C/(d*h))
      (div_nonneg hC (mul_nonneg hd.le hh.le)) (by
        intro b c hbc
        convert hPair b c hbc using 1
        apply congrArg (fun Q : Finset (Fin j→I) => ∑ w∈Q,W w)
        ext w
        simp only [Finset.mem_filter])
    unfold B
    convert hUnion using 1
    apply congrArg (fun Q : Finset (Fin j→I) => ∑ w∈Q,W w)
    ext w
    simp only [F,Finset.mem_filter]
  have hPart : G+B=(P^(j+1)) s s := by
    unfold G B
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    calc
      _ = ∑ w,W w := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : Function.Injective (Fin.cons (α := fun _ : Fin (j+1) => I) s w) <;>
          simp [F,hw]
      _ = _ := off_long_root_endpoint_word_sum P j s s
  let S : Finset (Fin j→I) := univ.filter (fun w=>F w∧offLongRootEndpointLive A j s s w)
  change |(S.card:ℝ)/h^j-h/d|≤_
  have hClean : h*G=(S.card:ℝ)/h^j := by
    have hc := off_long_root_endpoint_count_mass A P h hh hP j s F
    unfold G
    convert hc using 1
    all_goals
      first
      | (apply congrArg (fun Q : Finset (Fin j→I) => h*(∑ w∈Q,W w))
         ext w
         simp only [Finset.mem_filter])
      | (apply congrArg (fun Q : Finset (Fin j→I) => (Q.card:ℝ)/h^j)
         ext w
         simp only [S,Finset.mem_filter])
  rw [←hClean]
  have hD : |(P^(j+1)) s s - d⁻¹|≤e/d := by
    apply (le_div_iff₀ hd).2
    have hE : ((P^(j+1)) s s-d⁻¹)*d=d*(P^(j+1)) s s-1 := by
      field_simp [hd.ne']; ring
    calc
      _ = |((P^(j+1)) s s-d⁻¹)*d| := by rw [abs_mul,abs_of_pos hd]
      _ ≤ _ := by rwa [hE]
  have hEq : h*G-h/d=h*((P^(j+1)) s s-d⁻¹)-h*B := by
    rw [←hPart,div_eq_mul_inv]
    ring
  rw [hEq]
  have hAbs : |h*((P^(j+1)) s s-d⁻¹)-h*B|≤
      |h*((P^(j+1)) s s-d⁻¹)|+|h*B| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (h*((P^(j+1)) s s-d⁻¹)) (-(h*B))
  refine hAbs.trans ?_
  rw [abs_mul,abs_of_pos hh,abs_of_nonneg (mul_nonneg hh.le hB0)]
  have hp := add_le_add (mul_le_mul_of_nonneg_left hD hh.le) (mul_le_mul_of_nonneg_left hB hh.le)
  refine hp.trans_eq ?_
  field_simp [hh.ne',hd.ne']; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
