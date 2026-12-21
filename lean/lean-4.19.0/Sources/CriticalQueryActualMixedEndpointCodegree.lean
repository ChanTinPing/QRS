module

public import CriticalQueryTrueHostRWEndpoint
public import CriticalQueryPrivateCodegreeCenter
@[expose] public section

/-! A mixed pair is tested with the actual codegree, not in total
variation. Positivity allows the relative mixing error to pay only the
stationary average of codegree, rather than its maximum. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem positive_endpoint_product_relative (k : V→V→ℝ) (u v π : V→ℝ)
    (ε : ℝ) (hε : 0≤ε) (hk : ∀ x y,0≤k x y) (hπ : ∀ x,0<π x)
    (hu : ∀ x,|u x/π x-1|≤ε) (hv : ∀ x,|v x/π x-1|≤ε) :
    |(∑ x,∑ y,u x*v y*k x y)-(∑ x,∑ y,π x*π y*k x y)| ≤
      (2*ε+ε^2)*(∑ x,∑ y,π x*π y*k x y) := by
  have hmul : ∀ x y,|u x*v y-π x*π y|≤(2*ε+ε^2)*(π x*π y) := by
    intro x y
    let a := u x/π x-1
    let b := v y/π y-1
    have he : u x*v y-π x*π y=(a+b+a*b)*(π x*π y) := by
      dsimp [a,b]
      field_simp [(hπ x).ne',(hπ y).ne']
      ring
    have hA : |a|≤ε := hu x
    have hB : |b|≤ε := hv y
    have hab : |a*b|≤ε^2 := by
      rw [abs_mul,pow_two]
      exact mul_le_mul hA hB (abs_nonneg _) hε
    have H := (abs_add_le (a+b) (a*b)).trans (add_le_add (abs_add_le a b) le_rfl)
    rw [he,abs_mul,abs_of_nonneg (mul_nonneg (hπ x).le (hπ y).le)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hπ x).le (hπ y).le)
    linarith only [H,hA,hB,hab]
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [mul_sum]
  apply sum_le_sum
  intro x _
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro y _
  rw [←sub_mul,abs_mul,abs_of_nonneg (hk x y)]
  convert mul_le_mul_of_nonneg_right (hmul x y) (hk x y) using 1
  ring

omit [DecidableEq V] in
theorem actual_stationary_flat_l1_aux (π g : V→ℝ)
    (N : ℝ) (hN : 0<N) (hCard : (Fintype.card V:ℝ)=N)
    (hπ : ∀ x,π x=(1+g x)/N) :
    (∑ x,|π x-1/N|)≤Real.sqrt ((∑ x,(g x)^2)/N) := by
  have he (x : V) : π x-1/N=g x/N := by rw [hπ]; ring
  simp only [he,abs_div,abs_of_nonneg hN.le,←sum_div]
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _=>(1:ℝ)) (fun x=>|g x|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hCard,sq_abs] at hCS
  apply (nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_)
  rw [←pow_two,←pow_two,Real.sq_sqrt (by positivity),div_pow]
  calc
    _≤(N*(∑ x,(g x)^2))/N^2 := div_le_div_of_nonneg_right hCS (sq_nonneg _)
    _=_ := by field_simp; ring

theorem actual_host_mixed_endpoint_codegree
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : ∀ x,(neighbors G x).Nonempty) (δ : ℝ) (hδ : 0≤δ)
    (hD : 0<forestActualMeanDegree (univ : Finset V) G)
    (hmin : ∀ x,forestActualMeanDegree (univ : Finset V) G/2≤degreeReal G x)
    (hmax : ∀ x,degreeReal G x≤2*forestActualMeanDegree (univ : Finset V) G)
    (hOp : forestSpectralOpOK (univ : Finset V) G δ) (s t : ℕ) (a b : V)
    (ε : ℝ) (hε : 0≤ε)
    (he : let D := forestActualMeanDegree (univ : Finset V) G
          let v := forestUniformMean (univ : Finset V) (fun x=>(1-degreeReal G x/D)^2)
          let ω := Real.sqrt (12*(Real.sqrt δ/D)^2+18*v)
          (ω^s*(2*(Fintype.card V:ℝ))≤ε) ∧ (ω^t*(2*(Fintype.card V:ℝ))≤ε)) :
    let N := (Fintype.card V:ℝ)
    let D := forestActualMeanDegree (univ : Finset V) G
    let v := forestUniformMean (univ : Finset V) (fun x=>(1-degreeReal G x/D)^2)
    let u := fun x=>targetReach (ordinaryNeighborLaw G hN) x s a
    let w := fun x=>targetReach (ordinaryNeighborLaw G hN) x t b
    |(∑ x,∑ y,u x*w y*codegreeOff G x y)-
      (D^2/N+(∑ x,(degreeReal G x-D)^2)/N^2-D/N)|≤
      (8*(2*ε+ε^2)+12*Real.sqrt v)*D^2/N := by
  letI : Nonempty V := ⟨a⟩
  dsimp only
  let N := (Fintype.card V:ℝ)
  let D := forestActualMeanDegree (univ : Finset V) G
  let v := forestUniformMean (univ : Finset V) (fun x=>(1-degreeReal G x/D)^2)
  let π := forestHostStationary univ (forestAdjMatrix G)
  let k := codegreeOff G
  let u := fun x=>targetReach (ordinaryNeighborLaw G hN) x s a
  let w := fun x=>targetReach (ordinaryNeighborLaw G hN) x t b
  have hNpos : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have hAvg : (∑ x,degreeReal G x)=N*D := by
    simpa only [card_univ,degreeReal_eq_forest_univ_degree] using
      forest_actual_mean_degree_eq (univ : Finset V) G (by simpa only [card_univ] using hNpos)
  have hp (x : V) : π x=degreeReal G x/(N*D) := by
    unfold π forestHostStationary
    simp only [degreeReal_eq_forest_univ_degree,hAvg]
  have hp0 (x : V) : 0<π x := by
    rw [hp]
    exact div_pos ((half_pos hD).trans_le (hmin x)) (mul_pos hNpos hD)
  have hpmax (x : V) : π x≤2/N := by
    rw [hp,div_le_div_iff₀ (mul_pos hNpos hD) hNpos]
    have hh := mul_le_mul_of_nonneg_right (hmax x) hNpos.le
    linarith only [hh]
  have hpsum : (∑ x,π x)=1 := by
    simp_rw [hp]
    rw [←sum_div,hAvg,div_self (mul_pos hNpos hD).ne']
  have hrow (x : V) : (∑ y,k x y)≤4*D^2 := by
    have hh := real_codegree_column G x
    have hsum : (∑ y∈neighbors G x,degreeReal G y)≤degreeReal G x*(2*D) := by
      calc
        _≤∑ _y∈neighbors G x,2*D := sum_le_sum (fun y _=>hmax y)
        _=_ := by simp only [sum_const,nsmul_eq_mul]; rfl
    have hc : (∑ y,k x y)=(∑ y,codegreeOff G y x) := by
      apply sum_congr rfl
      intro y _
      exact off_codegree_symm G x y
    have hm := mul_le_mul_of_nonneg_right (hmax x) (show 0≤2*D by positivity)
    have hd0 : 0≤degreeReal G x := (half_pos hD).le.trans (hmin x)
    rw [hc]
    linarith only [hh,hsum,hm,hd0]
  have hbase : (∑ x,∑ y,π x*π y*k x y)≤8*D^2/N := by
    have hpoint (x : V) : (∑ y,π x*π y*k x y)≤π x*((2/N)*(4*D^2)) := by
      have hB : 0≤2/N := by positivity
      calc
        _≤∑ y,π x*((2/N)*k x y) := by
          apply sum_le_sum
          intro y _
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hpmax y) (off_codegree_nonneg G x y)) (hp0 x).le
        _=π x*((2/N)*(∑ y,k x y)) := by simp only [mul_sum]
        _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrow x) hB) (hp0 x).le
    calc
      _≤∑ x,π x*((2/N)*(4*D^2)) := sum_le_sum (fun x _=>hpoint x)
      _=_ := by rw [←sum_mul,hpsum,one_mul]; ring
  have hπlin (x : V) : π x=(1+(degreeReal G x/D-1))/N := by
    rw [hp]
    ring
  have hL1 : (∑ x,|π x-1/N|)≤Real.sqrt v := by
    have H := actual_stationary_flat_l1_aux π (fun x=>degreeReal G x/D-1)
      N hNpos rfl hπlin
    convert H using 2
    unfold v forestUniformMean
    rw [card_univ]
    congr 1
    apply sum_congr rfl
    intro x _
    ring
  have hcenter :
      (∑ x,∑ y,(1/N)*(1/N)*k x y)=
      D^2/N+(∑ x,(degreeReal G x-D)^2)/N^2-D/N := by
    rw [←uniform_codegree_center_exact G D Fintype.card_pos hAvg]
    simp only [←mul_sum]
    dsimp only [N,k]
    ring
  have hmix := positive_endpoint_product_relative k u w π ε hε
      (off_codegree_nonneg G) hp0
      (fun x=>(actual_host_rw_endpoint_mix G hN δ hδ hD hmin hOp s a x).trans he.1)
      (fun x=>(actual_host_rw_endpoint_mix G hN δ hδ hD hmin hOp t b x).trans he.2)
  have hflat := symmetric_rate_product_change k π (fun _=>1/N) (2/N) (1/N) (4*D^2)
      (off_codegree_nonneg G) (off_codegree_symm G)
      (fun x=>⟨(hp0 x).le,hpmax x⟩) (fun _=>⟨by positivity,le_rfl⟩) hrow
  change |(∑ x,∑ y,u x*w y*k x y)-_|≤_
  rw [←hcenter]
  refine (abs_sub_le _ (∑ x,∑ y,π x*π y*k x y) _).trans ?_
  apply (add_le_add hmix hflat).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity))
    (mul_le_mul_of_nonneg_left hL1 (by positivity))).trans_eq
  ring

#print axioms actual_host_mixed_endpoint_codegree
end
end JSP960.CriticalQuery.FixedSample
