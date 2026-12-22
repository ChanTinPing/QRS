module

public import CriticalQueryIdealPrivateWalks
@[expose] public section

/-! The reference codegree of two mixed private endpoints uses the
empirical squared-degree average. The error from replacing stationary
endpoints by uniform ones pays a row sum, not the maximum codegree. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem off_codegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    0≤codegreeOff G x y := by unfold codegreeOff; split <;> positivity

theorem off_codegree_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    codegreeOff G x y=codegreeOff G y x := by
  by_cases h : x=y
  · rw [h]
  · simp only [codegreeOff,ite_eq_right h,ite_eq_right (Ne.symm h)]
    have hc : hostHits G x (neighbors G y)=hostHits G y (neighbors G x) := by
      ext z
      simp only [hostHits,neighbors,mem_filter,mem_univ,true_and]
      tauto
    rw [hc]

theorem codegree_global_sum_from_degrees (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x,∑ y,codegreeOff G x y)=∑ x,((degreeReal G x)^2-degreeReal G x) := by
  rw [sum_comm]
  have h (y : V) := real_codegree_column G y
  have he (y : V) : (∑ x,codegreeOff G x y)=
      (∑ u∈neighbors G y,degreeReal G u)-degreeReal G y := by linarith only [h y]
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib]
  congr 1
  have hb (y : V) : (∑ x∈neighbors G y,degreeReal G x)=
      ∑ x,if G.Adj y x then degreeReal G x else 0 := by
    unfold neighbors hostHits
    rw [sum_filter]
  simp_rw [hb]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hAdj (y : V) : G.Adj y x ↔ G.Adj x y := G.adj_comm y x
  simp_rw [hAdj]
  rw [←sum_filter]
  change (∑ y∈neighbors G x,degreeReal G x)=(degreeReal G x)^2
  simp only [sum_const,nsmul_eq_mul,pow_two]
  rfl

theorem uniform_codegree_center_exact (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℝ)
    (hN : 0<Fintype.card V) (hAvg : (∑ x,degreeReal G x)=(Fintype.card V:ℝ)*D) :
    let N := (Fintype.card V:ℝ)
    (∑ x,∑ y,codegreeOff G x y)/N^2 =
      D^2/N+(∑ x,(degreeReal G x-D)^2)/N^2-D/N := by
  dsimp only
  rw [codegree_global_sum_from_degrees,sum_sub_distrib,hAvg]
  have hEnergy : (∑ x,(degreeReal G x-D)^2)=
      (∑ x,(degreeReal G x)^2)-(Fintype.card V:ℝ)*D^2 := by
    have h₁ (x : V) : (degreeReal G x-D)^2=
        (degreeReal G x)^2-(2*D)*degreeReal G x+D^2 := by ring
    simp only [h₁,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,hAvg]
    ring
  rw [hEnergy]
  have hn : (Fintype.card V:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hn]
  ring

/-! The weighted comparison is stated on an arbitrary nonnegative
symmetric kernel with bounded positive row sums, making it usable on
ordinary and conditional-hole host snapshots. -/
omit [DecidableEq V] in
theorem symmetric_rate_product_change (k : V→V→ℝ) (π σ : V→ℝ) (a b R : ℝ)
    (h : ∀ x y,0≤k x y) (hsym : ∀ x y,k x y=k y x)
    (hπ : ∀ x,0≤π x ∧ π x≤a) (hσ : ∀ x,0≤σ x ∧ σ x≤b)
    (hRow : ∀ x,(∑ y,k x y)≤R) :
    |(∑ x,∑ y,π x*π y*k x y)-(∑ x,∑ y,σ x*σ y*k x y)|≤
      ((a+b)*R)*(∑ x,|π x-σ x|) := by
  have hA (x : V) : (∑ y,π y*k x y)≤a*R := by
    have ha : 0≤a := (hπ x).1.trans (hπ x).2
    exact (sum_le_sum (s:=univ) (fun y _=>mul_le_mul_of_nonneg_right (hπ y).2 (h x y))).trans
      (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (hRow x) ha)
  have hB (x : V) : (∑ y,σ y*k x y)≤b*R := by
    have hb : 0≤b := (hσ x).1.trans (hσ x).2
    exact (sum_le_sum (s:=univ) (fun y _=>mul_le_mul_of_nonneg_right (hσ y).2 (h x y))).trans
      (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (hRow x) hb)
  have he : (∑ x,∑ y,π x*π y*k x y)-(∑ x,∑ y,σ x*σ y*k x y)=
      (∑ x,(π x-σ x)*(∑ y,π y*k x y))+
      (∑ x,(π x-σ x)*(∑ y,σ y*k x y)) := by
    have hxy : ∀ x y,π x*π y*k x y-σ x*σ y*k x y=
        (π x-σ x)*(π y*k x y)+(π y-σ y)*(σ x*k x y) := fun x y=>by ring
    simp only [←sum_sub_distrib,hxy,sum_add_distrib]
    congr 1
    · simp only [mul_sum]
    · rw [sum_comm]
      simp only [mul_sum]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      rw [hsym x y]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have ha : |∑ x,(π x-σ x)*(∑ y,π y*k x y)|≤(∑ x,|π x-σ x|)*(a*R) := by
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x _
    rw [abs_mul,abs_of_nonneg (sum_nonneg (fun y _=>mul_nonneg (hπ y).1 (h x y)))]
    exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)
  have hb : |∑ x,(π x-σ x)*(∑ y,σ y*k x y)|≤(∑ x,|π x-σ x|)*(b*R) := by
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x _
    rw [abs_mul,abs_of_nonneg (sum_nonneg (fun y _=>mul_nonneg (hσ y).1 (h x y)))]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  exact (add_le_add ha hb).trans_eq (by ring)

#print axioms uniform_codegree_center_exact
#print axioms symmetric_rate_product_change
end
end JSP960.CriticalQuery.FixedSample
