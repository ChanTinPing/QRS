module

public import ERMacroDensity
@[expose] public section

/-! Exact expected degree counts. Size bias of the public macro type is
cancelled by the number of whole stars in a macro of that type. -/
noncomputable section
namespace Response.ERLower.Macro
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology

theorem normalizer_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (normalizer d) atTop (𝓝 1) := by
  have t := (mass_total hd.le).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact t.congr fun K => (Fin.sum_univ_eq_sum_range (poissonMass d) (K+1)).symm

theorem mean_exact {d : ℝ} (hd : 0 < d) (K i a : ℕ) (ha : a ≤ K) :
    factoryMean (q hd K i) (blocks d K i) (host i) (a+1) =
      (2*(M d K i:ℝ)/host i) * poissonMass d a / (normalizer d K * ((a:ℝ)+1)) := by
  let z : Z K := ⟨a,Nat.lt_succ_of_le ha⟩
  have fc (x : I d K i) (j : Z K) : factoryDegree (blocks d K i) (a+1) x j =
      ((if j.val = a then count j else 0 : ℕ):ℝ) := by
    unfold factoryDegree blocks
    rw [← class_count]
    congr!
  have e (x : I d K i) : avg (q hd K i x) (factoryDegree (blocks d K i) (a+1) x) =
      poissonMass d a / normalizer d K * count z := by
    unfold avg
    rw [sum_eq_single z]
    · rw [fc,ite_eq_left (show z.val = a from rfl)]
      rfl
    · intro j _ hj
      have ne : j.val ≠ a := fun e => hj (Fin.ext e)
      simp [fc,ne]
    · exact fun h => (h (mem_univ _)).elim
  have h : (count z:ℝ)*((a:ℝ)+1) = 2*B K := by
    exact_mod_cast count_mul z
  have eq : (count z:ℝ) = 2*B K / ((a:ℝ)+1) := (eq_div_iff (by positivity)).mpr h
  simp only [factoryMean,e,sum_const,card_univ,nsmul_eq_mul,I,Fintype.card_fin,M,
    Nat.cast_mul,eq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem mean {d : ℝ} (hd : 0 < d) (K : ℕ → ℕ)
    (hB : Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0))
    (hK : Tendsto K atTop atTop) (a : ℕ) (ha : 0 < a) :
    Tendsto (fun i => factoryMean (q hd (K i) i) (blocks d (K i) i) (host i) a)
      atTop (𝓝 (poissonMass d a)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have lim := ((density hd K hB).mul_const (poissonMass d a)).div
    (((normalizer_tendsto hd).comp hK).mul_const ((a:ℝ)+1)) (by positivity)
  have e : d * poissonMass d a / (1*((a:ℝ)+1)) = poissonMass d (a+1) := by
    simp only [poissonMass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [hK.eventually (eventually_ge_atTop a)] with i hi
  exact (mean_exact hd _ _ _ hi).symm

#print axioms mean
end Response.ERLower.Macro
