module

public import Response.ERLower.PairOccupancy
public import Response.ERLower.ProductVariance
public import Response.SATModel.Clock
@[expose] public section

/-! A single physical endpoint edit moves at most two vertices in or
out of one degree class. Thus the exact one-vertex limit suffices. -/
open Finset Real Filter Equiv Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology BigOperators
noncomputable section
namespace Response.ERLower

private theorem degree_count_edit {n m : ℕ} (v : PairWord (Fin n) m) (i : Slots m) (y : Fin n) (a : ℕ) :
    |(histogram (pairDegree (Function.update v i y)) a:ℝ)-
      (histogram (pairDegree v) a:ℝ)|≤2 := by
  let A : Finset (Fin n) := {v i,y}
  let F (x : Fin n) : ℝ := (if pairDegree (Function.update v i y) x=a then 1 else 0)-
    (if pairDegree v x=a then 1 else 0)
  have hx (x : Fin n) (h : x∉A) : F x=0 := by
    have hn : v i≠x ∧ y≠x := by simpa [A,Ne.symm,eq_comm] using h
    have K := Profile.update v i y x
    rw [ite_eq_right hn.1,ite_eq_right hn.2,add_zero,add_zero] at K
    change pairDegree (Function.update v i y) x=pairDegree v x at K
    simp [F,K]
  have he : (∑ x,F x)=∑ x∈A,F x :=
    (sum_subset (subset_univ A) (fun x _ h => hx x h)).symm
  simp only [Profile.hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,← sum_sub_distrib]
  change |∑ x,F x|≤2
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (x : Fin n) : |F x|≤1 := by unfold F; split <;> split <;> norm_num
  refine (sum_le_sum fun x (_ : x∈A) => hs x).trans ?_
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have H := card_insert_le (a:=v i) ({y} : Finset (Fin n))
  simpa [A] using (show (A.card:ℝ)≤2 from by exact_mod_cast (show A.card≤2 by simpa [A] using H))

private theorem frequency_edit {n m : ℕ} (v : PairWord (Fin n) m) (i : Slots m) (y : Fin n) (a : ℕ) :
    |pairFrequency (Function.update v i y) a-pairFrequency v a|≤2/(n:ℝ) := by
  unfold pairFrequency
  rw [← sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤n from Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (degree_count_edit v i y a) (Nat.cast_nonneg n)

theorem occupancy_variance {n m : ℕ} [NeZero n] (a : ℕ) :
    finiteVar (uniform (PairWord (Fin n) m)) (fun v => pairFrequency v a)≤
      (2*(m:ℝ)/n)*(2/n) := by
  let f : PairWord (Fin n) m → ℝ := fun v => pairFrequency v a
  let μ := Probe.uniform (Fin n)
  let T : Slots m → Probe.Law (Fin n) := fun _ => μ
  have he : tensor T = uniform (PairWord (Fin n) m) := by
    apply Response.SATGraph.law_ext
    intro g
    simp [tensor,T,μ,avg,Probe.uniform]
  have H := variance_tensor T univ f (fun u v h => congrArg f (funext (fun i => h i (mem_univ i))))
  have Hs (i : Slots m) : effectAt T i f≤(2/(n:ℝ))^2 := by
    unfold effectAt
    have HH := Probe.mono (tensor T) (fun x => Probe.mono (T i) (fun y =>
      (show (f x-f (Function.update x i y))^2≤(2/(n:ℝ))^2 by
        rw [← sq_abs (f x-f (Function.update x i y)),abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) (frequency_edit x i y a) 2)))
    simpa only [avg_const] using HH
  have H' := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun i _ => Hs i)) (by norm_num : (0:ℝ)≤2)
  rw [he] at H
  refine H.trans (H'.trans_eq ?_)
  simp only [sum_const,card_univ,Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem degree_short_bound {n m : ℕ} [NeZero n] (p : ℕ → ℝ) (a : ℕ) :
    avg (uniform (PairWord (Fin n) m)) (fun v => degreeShort p v a)≤
      |p a-hitMass n m a|+√((2*(m:ℝ)/n)*(2/n)) := by
  let μ := uniform (PairWord (Fin n) m)
  let f : PairWord (Fin n) m → ℝ := fun v => pairFrequency v a
  let L := hitMass n m a
  have hL : avg μ f=L := frequency_mean a
  have hV := occupancy_variance (n:=n) (m:=m) a
  change finiteVar μ f≤_ at hV
  rw [finiteVar_centered,hL] at hV
  have hA : avg μ (fun x => |f x-L|)≤√((2*(m:ℝ)/n)*(2/n)) := by
    apply Real.le_sqrt_of_sq_le
    refine (finite_jensen μ (fun x => |f x-L|)).trans ?_
    simpa only [sq_abs] using hV
  have hPoint (v : PairWord (Fin n) m) : degreeShort p v a≤|p a-L|+|f v-L| := by
    unfold degreeShort
    apply max_le (by positivity)
    linarith only [le_abs_self (p a-L),neg_le_abs (f v-L)]
  apply (Probe.mono μ hPoint).trans
  rw [Probe.add,avg_const]
  exact add_le_add le_rfl hA

variable {N M : ℕ → ℕ} {d : ℝ} [∀ i,NeZero (N i)]

theorem target_shortfall_zero (hd : 0<d) (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => 2*(M i:ℝ)/N i) atTop (𝓝 d)) (a : ℕ) :
    Tendsto (fun i => avg (uniform (PairWord (Fin (N i)) (M i)))
      (fun v => degreeShort (poissonMass d) v a)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hV := hM.mul ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop h)
  rw [mul_zero] at hV
  have hS := (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp hV
  rw [sqrt_zero] at hS
  have hA := ((tendsto_const_nhds (x:=poissonMass d a)).sub (occupancy_mean_limit hd hN hM a)).abs
  rw [sub_self,abs_zero] at hA
  have hB := hA.add hS
  rw [add_zero] at hB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (fun i => Probe.nonneg _ (fun v => le_max_left 0 _)) (fun _ => degree_short_bound _ _)

theorem portfolio_edits_poisson {D : ℕ → Type} [∀ i,Fintype (D i)]
    (q : ∀ i,Probe.Law (D i)) (v : ∀ i,D i → PairWord (Fin (N i)) (M i))
    (hd : 0<d) (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => 2*(M i:ℝ)/N i) atTop (𝓝 d))
    (hSource : ∀ a : ℕ,0<a → Tendsto (fun i => avg (q i)
      (fun t => degreeShort (poissonMass d) (v i t) a)) atTop (𝓝 0)) :
    Tendsto (fun i => avg (q i) (fun t => pairEditRate (v i t))) atTop (𝓝 0) := by
  have hMass := Response.SATModel.poisson_first hd.le
  have hP : HasSum (fun a : ℕ => (a:ℝ)*poissonMass d a) d := by
    apply hMass.congr_fun
    intro a
    unfold Response.SATModel.poissonWeight poissonMass
    ring
  exact portfolio_edits_vanish v q (poissonMass d) hP hM hSource
    (fun a _ => target_shortfall_zero hd hN hM a)

end Response.ERLower

#print axioms Response.ERLower.portfolio_edits_poisson
#print axioms Response.ERLower.occupancy_variance
#print axioms Response.ERLower.target_shortfall_zero
