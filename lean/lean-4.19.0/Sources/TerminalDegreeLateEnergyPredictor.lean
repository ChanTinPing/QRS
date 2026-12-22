module

public import CriticalQueryActualLateNativeDegreeEnergyCarrier
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable
open scoped Classical
noncomputable section

private theorem terminal_mean_add {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (a b : Ω→ℝ) : pathMean P (fun ω=>a ω+b ω)=pathMean P a+pathMean P b := by
  simp only [pathMean,mul_add,sum_add_distrib]

private theorem terminal_mean_const {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (x : ℝ) : pathMean P (fun _=>x)=x := by
  unfold pathMean
  rw [←sum_mul,P.total,one_mul]

private theorem terminal_mean_mul_right {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (a : Ω→ℝ) (b : ℝ) : pathMean P (fun ω=>a ω*b)=pathMean P a*b := by
  unfold pathMean
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  ring

private theorem terminal_mean_finset_sum {Ω I : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (S : Finset I) (a : I→Ω→ℝ) :
    pathMean P (fun ω=>∑ i∈S,a i ω)=∑ i∈S,pathMean P (a i) := by
  unfold pathMean
  simp only [mul_sum]
  exact sum_comm

theorem terminal_degree_predictor_pair_identity {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (X Y : Ω→ℝ) (a b : ℝ) :
    pathMean P (fun ω=>(X ω-a)*(Y ω-b)) =
      (pathMean P (fun ω=>X ω*Y ω)-a*b) -
      b*(pathMean P X-a)-a*(pathMean P Y-b) := by
  have hf : (fun ω=>(X ω-a)*(Y ω-b))=
      fun ω=>((X ω*Y ω+X ω*(-b))+Y ω*(-a))+a*b := by
    funext ω
    ring
  rw [hf,terminal_mean_add,terminal_mean_add,terminal_mean_add,terminal_mean_const,
    terminal_mean_mul_right,terminal_mean_mul_right]
  ring

theorem terminal_degree_predictor_pair_upper {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (X Y : Ω→ℝ) (a b δX δY δXY : ℝ)
    (ha : 0≤a) (hb : 0≤b)
    (hX : |pathMean P X-a|≤δX) (hY : |pathMean P Y-b|≤δY)
    (hXY : |pathMean P (fun ω=>X ω*Y ω)-a*b|≤δXY) :
    pathMean P (fun ω=>(X ω-a)*(Y ω-b))≤δXY+b*δX+a*δY := by
  rw [terminal_degree_predictor_pair_identity]
  have hU := (le_abs_self _).trans hXY
  have hx := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hX) hb
  have hy := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hY) ha
  linarith only [hU,hx,hy]

theorem terminal_degree_predictor_diagonal {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (X : Ω→ℝ) (a : ℝ) (hX : ∀ ω,0≤X ω ∧ X ω≤1) (ha : 0≤a ∧ a≤1) :
    pathMean P (fun ω=>(X ω-a)^2)≤1 := by
  rw [←terminal_mean_const P 1]
  unfold pathMean
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
  change (X ω-a)^2≤1
  have h := hX ω
  nlinarith only [mul_nonneg (show 0≤1+(X ω-a) by linarith only [h.1,ha.2])
    (show 0≤1-(X ω-a) by linarith only [h.2,ha.1])]

set_option maxHeartbeats 650000 in
theorem terminal_degree_predictor_energy_upper {Ω V : Type*} [Fintype Ω] [Fintype V]
    [DecidableEq V] (P : FiniteLaw Ω) (H : V→Finset V) (X : Ω→V→V→ℝ)
    (Q δ : V→V→ℝ) (Δ : V→V→V→ℝ) (d : ℝ)
    (hD : ∀ v,((H v).card:ℝ)≤d)
    (hX : ∀ ω v y,0≤X ω v y ∧ X ω v y≤1)
    (hQ : ∀ v y,0≤Q v y ∧ Q v y≤1)
    (hδ : ∀ v y,|pathMean P (fun ω=>X ω v y)-Q v y|≤δ v y)
    (hΔ : ∀ v y z,y∈H v→z∈H v→y≠z→
      |pathMean P (fun ω=>X ω v y*X ω v z)-Q v y*Q v z|≤Δ v y z) :
    pathMean P (fun ω=>∑ v,(∑ y∈H v,(X ω v y-Q v y))^2) ≤
      (∑ v,((H v).card:ℝ))+(∑ v,∑ y∈H v,∑ z∈(H v).erase y,Δ v y z)+
      2*d*(∑ v,∑ y∈H v,δ v y) := by
  have hδ0 (v y : V) : 0≤δ v y := (abs_nonneg _).trans (hδ v y)
  rw [terminal_mean_finset_sum]
  have hOne (v : V) :
      pathMean P (fun ω=>(∑ y∈H v,(X ω v y-Q v y))^2) ≤
      ((H v).card:ℝ)+(∑ y∈H v,∑ z∈(H v).erase y,Δ v y z)+2*d*(∑ y∈H v,δ v y) := by
    let A (y : V) (ω : Ω) := X ω v y-Q v y
    let S := H v
    have hEq : (fun ω=>(∑ y∈S,A y ω)^2)=
      (fun ω=>∑ y∈S,∑ z∈S,A y ω*A z ω) := by
      funext ω
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
    change pathMean P (fun ω=>(∑ y∈S,A y ω)^2)≤_
    rw [hEq,terminal_mean_finset_sum]
    simp_rw [terminal_mean_finset_sum]
    have hLocal (y : V) (hy : y∈S) :
        (∑ z∈S,pathMean P (fun ω=>A y ω*A z ω)) ≤
        1+(∑ z∈S.erase y,Δ v y z)+(∑ z∈S,(δ v y+δ v z)) := by
      rw [←sum_erase_add S _ hy,add_comm]
      have hd : pathMean P (fun ω=>A y ω*A y ω)≤1 := by
        simpa only [A,pow_two] using terminal_degree_predictor_diagonal P (fun ω=>X ω v y) (Q v y) (fun ω=>hX ω v y) (hQ v y)
      have hZ : (∑ z∈S.erase y,pathMean P (fun ω=>A y ω*A z ω))≤
          (∑ z∈S.erase y,Δ v y z)+(∑ z∈S,(δ v y+δ v z)) := by
        have hh : ∑ z∈S.erase y,(δ v y+δ v z)≤∑ z∈S,(δ v y+δ v z) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun z _ _=>add_nonneg (hδ0 v y) (hδ0 v z))
        refine le_trans (b:=∑ z∈S.erase y,(Δ v y z+(δ v y+δ v z))) ?_ ?_
        · apply sum_le_sum
          intro z hz
          have hZ := mem_erase.mp hz
          have H := terminal_degree_predictor_pair_upper P (fun ω=>X ω v y) (fun ω=>X ω v z)
            (Q v y) (Q v z) (δ v y) (δ v z) (Δ v y z)
            (hQ v y).1 (hQ v z).1 (hδ v y) (hδ v z) (hΔ v y z hy hZ.2 hZ.1.symm)
          exact H.trans (by nlinarith only
            [mul_le_mul_of_nonneg_right (hQ v z).2 (hδ0 v y),
             mul_le_mul_of_nonneg_right (hQ v y).2 (hδ0 v z)])
        · rw [sum_add_distrib]
          exact add_le_add_right hh _
      linarith only [hd,hZ]
    refine (sum_le_sum hLocal).trans ?_
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    have hSym : (∑ y∈S, (S.card:ℝ)*δ v y)=(S.card:ℝ)*(∑ y∈S,δ v y) := by rw [mul_sum]
    rw [hSym]
    have hCs := mul_le_mul_of_nonneg_right (hD v) (sum_nonneg (s:=H v) (fun y _=>hδ0 v y))
    dsimp [S] at *
    linarith only [hCs]
  refine (sum_le_sum (fun v _=>hOne v)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,mul_sum]


/-- The companion only provides a collision witness chart.  It is not
conditioned to survive for either of the two marginal discrepancies. -/
theorem terminal_degree_predictor_energy_companions {Ω V : Type*} [Fintype Ω] [Fintype V]
    [DecidableEq V] (P : FiniteLaw Ω) (H : V→Finset V) (X : Ω→V→V→ℝ)
    (Q : V→V→ℝ) (R : V→V→V→ℝ)
    (hX : ∀ ω v y,0≤X ω v y ∧ X ω v y≤1)
    (hQ : ∀ v y,0≤Q v y ∧ Q v y≤1)
    (hW : ∀ v y z,y∈H v→z∈H v→y≠z→
      |pathMean P (fun ω=>X ω v y)-Q v y|≤R v y z ∧
      |pathMean P (fun ω=>X ω v z)-Q v z|≤R v y z ∧
      |pathMean P (fun ω=>X ω v y*X ω v z)-Q v y*Q v z|≤R v y z) :
    pathMean P (fun ω=>∑ v,(∑ y∈H v,(X ω v y-Q v y))^2) ≤
      (∑ v,((H v).card:ℝ))+3*(∑ v,∑ y∈H v,∑ z∈(H v).erase y,R v y z) := by
  rw [terminal_mean_finset_sum]
  have hOne (v : V) :
      pathMean P (fun ω=>(∑ y∈H v,(X ω v y-Q v y))^2) ≤
      ((H v).card:ℝ)+3*(∑ y∈H v,∑ z∈(H v).erase y,R v y z) := by
    let A (y : V) (ω : Ω) := X ω v y-Q v y
    let S := H v
    have hEq : (fun ω=>(∑ y∈S,A y ω)^2)=
      (fun ω=>∑ y∈S,∑ z∈S,A y ω*A z ω) := by
      funext ω
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
    change pathMean P (fun ω=>(∑ y∈S,A y ω)^2)≤_
    rw [hEq,terminal_mean_finset_sum]
    simp_rw [terminal_mean_finset_sum]
    have hRow (y : V) (hy : y∈S) :
      (∑ z∈S,pathMean P (fun ω=>A y ω*A z ω))≤
        1+∑ z∈S.erase y,3*R v y z := by
      rw [←sum_erase_add S _ hy,add_comm]
      have hd : pathMean P (fun ω=>A y ω*A y ω)≤1 := by
        simpa only [A,pow_two] using terminal_degree_predictor_diagonal P (fun ω=>X ω v y) (Q v y) (fun ω=>hX ω v y) (hQ v y)
      apply add_le_add hd
      apply sum_le_sum
      intro z hz
      obtain ⟨hne,hz'⟩ := mem_erase.mp hz
      obtain ⟨hY,hZ,hJ⟩ := hW v y z hy hz' hne.symm
      have hR : 0≤R v y z := (abs_nonneg _).trans hY
      have H := terminal_degree_predictor_pair_upper P (fun ω=>X ω v y) (fun ω=>X ω v z)
        (Q v y) (Q v z) (R v y z) (R v y z) (R v y z) (hQ v y).1 (hQ v z).1 hY hZ hJ
      exact H.trans (by nlinarith only
        [mul_le_mul_of_nonneg_right (hQ v z).2 hR,mul_le_mul_of_nonneg_right (hQ v y).2 hR])
    refine (sum_le_sum hRow).trans_eq ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    simp only [←mul_sum]
    rfl
  refine (sum_le_sum (fun v _=>hOne v)).trans_eq ?_
  rw [sum_add_distrib,mul_sum]

#print axioms terminal_degree_predictor_energy_companions
#print axioms terminal_degree_predictor_energy_upper
end
end JSP960.TerminalDegreeAdaptive
