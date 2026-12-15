import Response.Regular.DotRegularLowCompat
import Response.Regular.DotRegularLowUniform

noncomputable section
open Real Finset
open scoped Classical
namespace Response.Regular.LowDegree
attribute [local irreducible] Finset.univ

abbrev Sockets (D n : ℕ) := Fin n × Fin D

def layoutIndicator {D n : ℕ} (a : Layout D n) (f : Pairing (Sockets D n)) : ℝ :=
  @ite ℝ (∀ u, layoutColor a (f.val u) = layoutColor a u) (Classical.propDecidable _) 1 0

def uniformPairAvg {I : Type*} [Fintype I] (g : Pairing I → ℝ) : ℝ :=
  (∑ x, g x) / (Fintype.card (Pairing I) : ℝ)

def layoutDensity {D n : ℕ} (f : Pairing (Sockets D n)) : ℝ :=
  ∑ a : Layout D n, layoutWeight D n * layoutIndicator a f

theorem uniformPairAvg_event {I : Type*} [Fintype I] (E : Pairing I → Prop) :
    uniformPairAvg (fun f => if E f then 1 else 0) = matchingProbability E := by
  unfold uniformPairAvg matchingProbability
  rw [← Finset.sum_filter]
  simp

theorem single_layoutAvg {D n : ℕ} (a : Layout D n) :
    uniformPairAvg (I := Sockets D n) (layoutIndicator a) = compatibleProb (layoutColor a) := by
  unfold layoutIndicator compatibleProb
  exact uniformPairAvg_event (I := Sockets D n) (fun f => ∀ u, layoutColor a (f.val u) = layoutColor a u)

theorem joint_layoutAvg {D n : ℕ} (a b : Layout D n) :
    uniformPairAvg (fun f => layoutIndicator a f * layoutIndicator b f) =
      compatibleProb (jointColor a b) := by
  unfold compatibleProb
  rw [← uniformPairAvg_event]
  congr 1
  funext f
  unfold layoutIndicator
  simp only [compatible_joint_iff a b f]
  split_ifs <;> simp_all


theorem uniformPairAvg_sum_mul {I A : Type*} [Fintype I] [Fintype A]
    (w : A → ℝ) (f : A → Pairing I → ℝ) :
    uniformPairAvg (fun x => ∑ a, w a*f a x) = ∑ a, w a * uniformPairAvg (f a) := by
  unfold uniformPairAvg
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl (fun a _ => by rw [← Finset.mul_sum,mul_div_assoc])

theorem density_mean {D n : ℕ} (hD : 2 ≤ D) (ht : Even (D*n)) :
    uniformPairAvg (fun f : Pairing (Sockets D n) => layoutDensity f) = singleAccept D n := by
  unfold layoutDensity
  rw [uniformPairAvg_sum_mul]
  simp_rw [single_layoutAvg,compatible_layout hD ht]
  rw [← Finset.sum_mul,layoutWeight_sum D n hD,one_mul]

theorem density_second_mean {D n : ℕ} :
    uniformPairAvg (fun f : Pairing (Sockets D n) => layoutDensity f^2) =
      ∑ a : Layout D n, ∑ b : Layout D n,
        layoutWeight D n * (layoutWeight D n * compatibleProb (jointColor a b)) := by
  unfold uniformPairAvg layoutDensity
  simp only [pow_two, Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  have e (f : Pairing (Sockets D n)) :
      (layoutWeight D n * layoutIndicator a f) * (layoutWeight D n * layoutIndicator b f) =
        layoutWeight D n * (layoutWeight D n * (layoutIndicator a f * layoutIndicator b f)) := by ring
  have e' (f : Pairing (Sockets D n)) :
      (layoutWeight D n * layoutIndicator b f) * (layoutWeight D n * layoutIndicator a f) =
        layoutWeight D n * (layoutWeight D n * (layoutIndicator a f * layoutIndicator b f)) := by ring
  first | simp_rw [e] | simp_rw [e']
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_div_assoc,mul_div_assoc]
  exact congrArg (fun r => layoutWeight D n * (layoutWeight D n * r)) (joint_layoutAvg a b)

#print axioms density_mean
#print axioms density_second_mean

theorem layout_pairRatio_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ D n : ℕ, 4 < D → 0 < n → Even (D*n) → ∀ a b : Layout D n,
      compatibleProb (jointColor a b) / singleAccept D n^2 ≤
        C * exp ((2-degreeGap D)*(n:ℝ)*berKL ((layoutOverlap a b : ℝ)/(2*n)) (2/D)) := by
  obtain ⟨C,hC,g⟩ := actual_pairing_exp_bound
  refine ⟨C,hC,?_⟩
  intro D n hD hn ht a b
  by_cases hEven : Even (layoutOverlap a b)
  · rw [compatible_joint_even (by omega) ht a b hEven]
    let j := layoutOverlap a b
    let A := j/2
    let B := (2*n-j)/2
    let K := ((D-4)*n+j)/2
    let T := D*n/2
    let Q := ((D-2)*n)/2
    have a' : 2*A = j := by obtain ⟨r,hr⟩ := hEven; dsimp [j,A] at *; omega
    have le : j ≤ 2*n := actual_layout_overlap_le a b
    have b' : 2*B = 2*n-j := by obtain ⟨r,hr⟩ := hEven; dsimp [j,B] at *; omega
    have k' : 2*K = (D-4)*n+j := by
      obtain ⟨q,hq⟩ := ht
      obtain ⟨r,hr⟩ := hEven
      have hM := Nat.sub_mul D 4 n
      have hle := Nat.mul_le_mul_right n (show 4 ≤ D by omega)
      dsimp [j,K] at *
      omega
    have t' : 2*T = D*n := by obtain ⟨q,hq⟩ := ht; dsimp [T]; omega
    have q' : 2*Q = (D-2)*n := by
      obtain ⟨q,hq⟩ := ht
      have hM := Nat.sub_mul D 2 n
      have hle := Nat.mul_le_mul_right n (show 2 ≤ D by omega)
      dsimp [Q]
      omega
    change (evenPairCount A * evenPairCount B^2 * evenPairCount K / evenPairCount T) /
      singleAccept D n^2 ≤ _
    have e : (evenPairCount A * evenPairCount B^2 * evenPairCount K / evenPairCount T) /
        singleAccept D n^2 = pairRatio A B K T n Q := by
      unfold pairRatio singleAccept
      change _ / ((evenPairCount n*evenPairCount Q)/evenPairCount T)^2 = _
      field_simp [(evenPairCount_pos A).ne',(evenPairCount_pos B).ne',(evenPairCount_pos K).ne',
        (evenPairCount_pos T).ne',(evenPairCount_pos n).ne',(evenPairCount_pos Q).ne']
    rw [e]
    have lD : (4:ℝ) < D := by exact_mod_cast hD
    have ln : 0 < (n:ℝ) := by exact_mod_cast hn
    have jn : (j:ℝ) ≤ 2*n := by exact_mod_cast le
    have ca : ((2*A:ℕ):ℝ) = j := by exact_mod_cast a'
    have cb : ((2*B:ℕ):ℝ) = 2*n-j := by rw [b']; push_cast [Nat.cast_sub le]; rfl
    have ck : ((2*K:ℕ):ℝ) = ((D:ℝ)-4)*n+j := by
      rw [k']; push_cast [Nat.cast_sub (show 4 ≤ D by omega)]; rfl
    have ct : ((2*T:ℕ):ℝ) = D*n := by exact_mod_cast t'
    have cq : ((2*Q:ℕ):ℝ) = ((D:ℝ)-2)*n := by
      rw [q']; push_cast [Nat.cast_sub (show 2 ≤ D by omega)]; rfl
    have hh := g D n j A B K T n Q lD ln (by positivity) jn ca cb ck ct (by push_cast; rfl) cq
    change pairRatio A B K T n Q ≤ C*exp ((2-degreeGap (D:ℝ))*(n:ℝ)*berKL ((j:ℝ)/(2*n)) (2/D))
    rw [mul_comm (2-degreeGap (D:ℝ)) (n:ℝ)]
    exact hh
  · rw [compatible_joint_odd a b hEven,zero_div]
    positivity

theorem actual_density_second_bound (D : ℕ) (hD : 4 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → Even (D*n) →
      uniformPairAvg (fun f : Pairing (Sockets D n) => layoutDensity f^2) ≤
        K * singleAccept D n^2 := by
  obtain ⟨C,hC,hpair⟩ := layout_pairRatio_bound
  obtain ⟨C',hC',hover⟩ := actual_overlap_uniform_moment D hD
  refine ⟨C*C',mul_pos hC hC',?_⟩
  intro n hn ht
  have weight : 0 ≤ layoutWeight D n := by unfold layoutWeight; positivity
  have base : 0 < singleAccept D n^2 := pow_pos (singleAccept_pos D n) _
  rw [density_second_mean]
  have bound (a : Layout D n) :
      (∑ b : Layout D n, layoutWeight D n * compatibleProb (jointColor a b)) ≤
        C * C' * singleAccept D n^2 := by
    calc
      _ ≤ ∑ b : Layout D n, (C * singleAccept D n^2) * (layoutWeight D n *
          exp ((2-degreeGap D)*(n:ℝ)*berKL ((layoutOverlap a b : ℝ)/(2*n)) (2/D))) := by
        apply Finset.sum_le_sum
        intro b _
        have hh := (div_le_iff₀ base).1 (hpair D n hD hn ht a b)
        convert mul_le_mul_of_nonneg_left hh weight using 1
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        convert mul_le_mul_of_nonneg_left (hover n hn a) (mul_nonneg hC.le base.le) using 1
        ring
  calc
    _ = ∑ a : Layout D n, layoutWeight D n * (∑ b : Layout D n,
      layoutWeight D n * compatibleProb (jointColor a b)) :=
      Finset.sum_congr rfl (fun a _ => (Finset.mul_sum ..).symm)
    _ ≤ ∑ a : Layout D n, layoutWeight D n * (C*C'*singleAccept D n^2) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (bound a) weight
    _ = _ := by rw [← Finset.sum_mul,layoutWeight_sum D n (by omega),one_mul]

#print axioms actual_density_second_bound

def plantedMass {D n : ℕ} (E : Pairing (Sockets D n) → Prop) : ℝ :=
  uniformPairAvg (fun f => if E f then layoutDensity f else 0) / singleAccept D n

theorem uniformPairAvg_cauchy_event {I : Type*} [Fintype I] (E : Pairing I → Prop)
    (Z : Pairing I → ℝ) :
    (uniformPairAvg (fun f => if E f then Z f else 0))^2 ≤
      matchingProbability E * uniformPairAvg (fun f => (Z f)^2) := by
  let flag (f : Pairing I) : ℝ := if E f then 1 else 0
  have e (f : Pairing I) : flag f * Z f = (if E f then Z f else 0) := by
    unfold flag
    split_ifs <;> simp
  have ff (f : Pairing I) : flag f^2 = flag f := by
    unfold flag
    split_ifs <;> simp
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ flag Z
  simp_rw [e,ff] at h
  have E' : uniformPairAvg flag = matchingProbability E := uniformPairAvg_event E
  rw [← E']
  unfold uniformPairAvg
  rw [div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem true_planted_mass_contiguity (D : ℕ) (hD : 4 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → Even (D*n) →
      ∀ E : Pairing (Sockets D n) → Prop, plantedMass E^2 ≤ K*matchingProbability E := by
  obtain ⟨K,hK,h⟩ := actual_density_second_bound D hD
  refine ⟨K,hK,?_⟩
  intro n hn ht E
  have hE : 0 ≤ matchingProbability E := by unfold matchingProbability; positivity
  unfold plantedMass
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos (singleAccept_pos D n) _)).2
  calc
    _ ≤ matchingProbability E * uniformPairAvg (fun f => (layoutDensity f)^2) :=
      uniformPairAvg_cauchy_event E (fun f => layoutDensity f)
    _ ≤ matchingProbability E * (K * singleAccept D n^2) :=
      mul_le_mul_of_nonneg_left (h n hn ht) hE
    _ = _ := by ring

#print axioms true_planted_mass_contiguity
end Response.Regular.LowDegree