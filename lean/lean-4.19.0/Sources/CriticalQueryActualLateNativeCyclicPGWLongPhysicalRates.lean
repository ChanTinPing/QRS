module

public import CriticalQueryActualLateNativeCyclicPGWLongIntensity
public import CriticalQueryTrueResidualForestNativeWeightedCycle
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

set_option maxHeartbeats 5000000 in
theorem native_pgw_long_physical_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B q lam μ δ E : ℝ) (φ : V→ℝ)
    (hR : 1≤R) (hB : 0≤B) (hBU : B≤R^(1/200:ℝ))
    (hq : 0≤q) (hlam : R/8≤lam) (hμ : 0≤μ) (hδ : 0≤δ) (hδU : δ≤1/4) (hE : 0≤E)
    (hV : (Fintype.card V:ℝ)≤R^2) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (hev : ∀x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hDeg : ∀x,degreeReal G x≤2*R)
    (hCode : ∀x y,x≠y → residualRawTwoWalks G x y≤B)
    (hν : R^(-41/200:ℝ)/128≤1-q*lam) (hμg : R^(-41/200:ℝ)/128≤1-μ)
    (I : Finset ℕ) (M : ℕ) (hI : I⊆range M) (hMin : ∀j∈I,5≤j) :
    let P := forestPerronTransition (forestAdjMatrix G) lam φ
    let w := forestPerronMass φ
    (∀ x y,∀ j≥3,forestKernelIterate univ P (forestPointAtom y) j x≤12288/R^2) →
    (∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) →
    forestWalkTrace univ P 6-1≤E →
    (∑ j∈I,|q^(j+1)*(forestCoreCatalogLength G (j+1)).card-μ^(j+1)/(2*((j:ℝ)+1))|)≤
      E+64*|q*lam-μ|/R^(-41/200:ℝ)+5000000000000*R^(-29/50:ℝ) := by
  intro P w hRet hCenter hSix
  let b := 32/R
  let c := (256*B+12288)/R^2
  let z := 1-R^(-41/200:ℝ)/128
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hl : 0<lam := (show 0<R/8 by positivity).trans_le hlam
  have hp (x : V) : 0<φ x := by linarith only [(hφ x).1]
  have hz : z<1 := by
    unfold z
    exact sub_lt_self _ (by positivity)
  have hνz : q*lam≤z := by unfold z; linarith only [hν]
  have hμz : μ≤z := by unfold z; linarith only [hμg]
  have hb : 0≤b := by unfold b; positivity
  have hc : 0≤c := by unfold c; positivity
  have hB1 (x y : V) : P x y≤b := by
    unfold P forestPerronTransition
    have hD : 0<lam*φ x := mul_pos hl (hp x)
    have hRlim : lam*φ x≥R/16 := by
      have ha := mul_le_mul hlam (hφ x).1 (by norm_num : (0:ℝ)≤1/2) hl.le
      linarith only [ha]
    apply (div_le_iff₀ hD).mpr
    have hUp : forestAdjMatrix G x y*φ y≤2 := by
      unfold forestAdjMatrix
      split <;> simp [(hφ y).2]
    refine hUp.trans ?_
    calc
      _ = b*(R/16) := by unfold b; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRlim hb
  have hP2 (x y : V) (hh : x≠y) :
      forestKernelIterate univ P (forestPointAtom y) 2 x≤c := by
    unfold P
    rw [forest_perron_two_step_codegree _ _ _ hl.ne' (fun x=>(hp x).ne')]
    have hDen : 0<lam^2*φ x := mul_pos (pow_pos hl _) (hp x)
    have h1 : R^2/128≤lam^2*φ x := by
      have h := mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤R/8) hlam 2)
        (hφ x).1 (by norm_num : (0:ℝ)≤1/2) (by positivity : 0≤lam^2)
      convert h using 1; ring
    have h2 : residualRawTwoWalks G x y*φ y≤2*B :=
      (mul_le_mul (hCode x y hh) (hφ y).2 (hp y).le hB).trans_eq (by ring)
    calc
      _ ≤ (2*B)/(lam^2*φ x) := div_le_div_of_nonneg_right h2 hDen.le
      _ ≤ (2*B)/(R^2/128) := div_le_div_of_nonneg_left (by positivity) (by positivity) h1
      _ = 256*B/R^2 := by field_simp; ring
      _ ≤ c := by unfold c; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hLong (x y : V) (h : x≠y) (j : ℕ) (hj : 2≤j) :
      forestKernelIterate univ P (forestPointAtom y) j x≤c := by
    by_cases h2 : j=2
    · simpa only [h2] using hP2 x y h
    · refine (hRet x y j (by omega)).trans ?_
      unfold c
      exact div_le_div_of_nonneg_right (by linarith only [hB] : (12288:ℝ)≤256*B+12288) (by positivity)
  have hTrace (j : ℕ) (hj : 3≤j) : forestWalkTrace univ P j≤1+12287 := by
    unfold forestWalkTrace
    have h := sum_le_sum (s:=(univ:Finset V)) (fun x _=>hRet x x j hj)
    rw [sum_const,nsmul_eq_mul,card_univ] at h
    refine h.trans ?_
    have h' := mul_le_mul_of_nonneg_right hV (show 0≤12288/R^2 by positivity)
    refine h'.trans_eq ?_
    field_simp
    norm_num
  have hDeg' (x : V) : (∑ y,@ite ℝ (G.Adj x y) (Classical.propDecidable _) 1 0)≤2*R := by
    change forestHostDegree univ (forestAdjMatrix G) x≤_
    exact (forest_adj_degree_card univ G x).le.trans (hDeg x)
  let Z := b*(1+12287)+(Fintype.card V:ℝ)*(2*R)*c^2
  have hMain := native_cyclic_perron_long_intensity_l1 G q lam φ hq hl hp hev b c (2*R) δ E 12287 μ z
    hb hc (by positivity) hδ (by linarith) hE (by norm_num) hμ hz hνz hμz I M hI hMin
    hB1 hDeg' hLong hCenter hTrace hSix
  change _≤(E/(1-√δ)+|q*lam-μ|/(1-z)+Z/(1-z)^2)/2 at hMain
  have hSQ : √δ≤1/2 := by
    calc
      _ ≤ √((1:ℝ)/4) := Real.sqrt_le_sqrt hδU
      _ = _ := by norm_num [show (1:ℝ)/4=(1/2)^2 by norm_num]
  have hd : 0<R^(-41/200:ℝ) := by positivity
  have hd' : 1-z=R^(-41/200:ℝ)/128 := by unfold z; ring
  have hDen1 : E/(1-√δ)≤2*E := by
    apply (div_le_iff₀ (by linarith only [hSQ])).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hSQ hE]
  have heq (x y : ℝ) : x/(y/128)=128*x/y := by ring
  have hμ1 : |q*lam-μ|/(1-z)=128*|q*lam-μ|/R^(-41/200:ℝ) := by rw [hd',heq]
  have ht (a b : ℝ) : R^a*R^b=R^(a+b) := (Real.rpow_add hR0 _ _).symm
  have hcU : c≤12544*R^(-399/200:ℝ) := by
    have hB0 : 1≤R^(1/200:ℝ) := Real.one_le_rpow hR (by norm_num)
    calc
      _ ≤ (12544*R^(1/200:ℝ))/R^2 := by
        unfold c
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [hB0,hBU]
      _ = _ := by
        rw [div_eq_mul_inv,←Real.rpow_natCast,←Real.rpow_neg hR0.le,mul_assoc,ht]
        norm_num
  have hZ1 : b*(1+12287)≤393216*R^(-99/100:ℝ) := by
    unfold b
    have h := Real.rpow_le_rpow_of_exponent_le hR (show (-1:ℝ)≤ -99/100 by norm_num)
    rw [Real.rpow_neg_one] at h
    convert mul_le_mul_of_nonneg_left h (show (0:ℝ)≤393216 by norm_num) using 1; ring
  have hZ2 : (Fintype.card V:ℝ)*(2*R)*c^2≤(2*12544^2)*R^(-99/100:ℝ) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hV (by positivity))
      (pow_le_pow_left₀ hc hcU 2) (by positivity) (by positivity)).trans_eq ?_
    calc
      _ = (2*12544^2)*(R^2*R*(R^(-399/200:ℝ))^2) := by ring
      _ = _ := by
        congr 1
        have h3 : R^2*R=R^(3:ℝ) := by
          rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
          ring
        have he : (R^(-399/200:ℝ))^2=R^(-399/100:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hR0.le]
          norm_num
        rw [h3,he,ht]
        norm_num
  have hZ : Z≤(2*12544^2+393216)*R^(-99/100:ℝ) := by
    unfold Z
    linarith only [hZ1,hZ2]
  have hZZ : Z/(1-z)^2≤10000000000000*R^(-29/50:ℝ) := by
    rw [hd']
    refine (div_le_div_of_nonneg_right hZ (by positivity)).trans ?_
    have he : (R^(-41/200:ℝ)/128)^2=R^(-41/100:ℝ)/128^2 := by
      rw [div_pow,←Real.rpow_natCast,←Real.rpow_mul hR0.le]
      norm_num
    rw [he,div_div_eq_mul_div,div_eq_mul_inv,←Real.rpow_neg hR0.le]
    calc
      _ = ((2*12544^2+393216)*128^2)*(R^(-99/100:ℝ)*R^(-(-41/100:ℝ))) := by ring
      _ ≤ _ := by
        rw [ht,show (-99/100:ℝ)+ -(-41/100)=-29/50 by norm_num]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine hMain.trans ?_
  rw [hμ1,show 128*|q*lam-μ|/R^(-41/200:ℝ)=2*(64*|q*lam-μ|/R^(-41/200:ℝ)) by ring]
  linarith only [hDen1,hZZ]

#print axioms native_pgw_long_physical_budget
end
end JSP960.CriticalQuery.FixedSample
