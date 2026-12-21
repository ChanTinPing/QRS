module

public import Response.ERLower.PriorWindow
public import Response.ERLower.PriorTail
public import Response.ERLower.RawVariation
public import Response.ERLower.PoissonTail
@[expose] public section

/-! Global and bad-prior weighted charges before taking the two Poisson
tails. Bounds are linear in the genuine joint posterior defect. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {D X : Type} [Fintype D] [Fintype X] {k n : ℕ}

def floorPrice (k : ℕ) : ℝ := ((1-1/(k:ℝ))⁻¹)^2

theorem floorPrice_nn (k : ℕ) : 0≤floorPrice k := sq_nonneg _

theorem reciprocal_floor (hk : 2≤k) :
    0<1-1/(k:ℝ) := by
  have h : (2:ℝ)≤k := by exact_mod_cast hk
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity : (0:ℝ)<k)).mpr (by linarith))

theorem full_input_variation (p q : Fin n → Letter k) (hk : 2≤k)
    (hq : ∀ i a,(q i).p a≤1/(k:ℝ)) :
    tiltedSquare (List.ofFn p) (List.ofFn q) ≤
      32*(n:ℝ)*k*(floorPrice k)^n*(∑ i,normChange (p i) (q i)) := by
  have hZ := validity_floor (List.ofFn q) hk (fun l hl a => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact hq i a)
  rw [List.length_ofFn] at hZ
  have hP := pow_pos (reciprocal_floor hk) n
  have hY := global_tilted_defect (List.ofFn p) (List.ofFn q) (hP.trans_le hZ)
  refine hY.trans ?_
  have hSq := raw_array_square p q
  have h₁ := mul_le_mul_of_nonneg_left hSq (by norm_num : (0:ℝ)≤8)
  have h₂ := pow_le_pow_left₀ hP.le hZ 2
  refine (div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
  have hnc : 0≤(∑ i,normChange (p i) (q i)) := sum_nonneg (fun i _ => sum_nonneg (fun _ _ => sq_nonneg _))
  refine (div_le_div_of_nonneg_left (by positivity : 0≤8*(4*(n:ℝ)*k*(∑ i,normChange (p i) (q i))))
    (sq_pos_of_pos hP) h₂).trans_eq ?_
  unfold floorPrice
  rw [div_eq_mul_inv,← inv_pow,← inv_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]
  ring

theorem iid_at_avg (μ : Probe.Law X) (f : X → ℝ) (i : Fin n) :
    avg (iid μ (Fin n)) (fun x => f (x i)) = avg μ f := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [iid_as_tensor,tensor_at _ i]
    simp only [Fin.insertNth_apply_same,avg_const]

theorem full_cavity_variation (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (hk : 2≤k) (hq : ∀ d a,(q d).p a≤1/(k:ℝ)) :
    avg (iid (disintegration u v) (Fin n)) (fun z => tiltedSquare (word p (Prod.snd ∘ z))
      (word q (Prod.fst ∘ z))) ≤ 32*k*(n:ℝ)^2*(floorPrice k)^n*inputDefect u v q p := by
  let m := disintegration u v
  let F := fun z : D × X => normChange (p z.2) (q z.1)
  have hp (x : Fin n → D × X) :
      tiltedSquare (word p (Prod.snd ∘ x)) (word q (Prod.fst ∘ x)) ≤
        32*(n:ℝ)*k*(floorPrice k)^n*(∑ i,F (x i)) :=
    full_input_variation _ _ hk (fun i a => hq (x i).1 a)
  refine (Probe.mono _ hp).trans_eq ?_
  rw [Probe.scale,avg_finite_sum]
  change 32*(n:ℝ)*k*(floorPrice k)^n*(∑ i : Fin n, avg (iid m (Fin n)) (fun x => F (x i))) = _
  simp_rw [iid_at_avg m F]
  have hF : avg m F = inputDefect u v q p :=
    avg_disintegration u v (fun d x => normChange (p x) (q d))
  rw [hF]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem bad_prior_variation (u : Probe.Law D) (v : D → Probe.Law X)
    (U : D → ℝ) (q : D → Letter k) (p : X → Letter k) (hk : 2≤k)
    (hq : ∀ d a,(q d).p a≤1/(k:ℝ)) (hU : ∀ d,U d∈Set.Icc (0:ℝ) 1) (T : ℝ) :
    avg (iid (disintegration u v) (Fin (n+1))) (fun z =>
      if T≤∑ i,U (z i).1 then tiltedSquare (word p (Prod.snd ∘ z)) (word q (Prod.fst ∘ z)) else 0) ≤
    32*k*((n:ℝ)+1)^2*(floorPrice k)^(n+1)*
      exp (1-T+(n:ℝ)*(exp 1-1)*avg u U)*inputDefect u v q p := by
  let m := disintegration u v
  let F := fun z : D × X => normChange (p z.2) (q z.1)
  let A := fun z : D × X => U z.1
  let C : ℝ := 32*((n:ℝ)+1)*k*(floorPrice k)^(n+1)
  have hp (x : Fin (n+1) → D × X) :
      (if T≤∑ i,A (x i) then tiltedSquare (word p (Prod.snd ∘ x)) (word q (Prod.fst ∘ x)) else 0) ≤
        C*(if T≤∑ i,A (x i) then ∑ i,F (x i) else 0) := by
    split
    · simpa only [Nat.cast_succ,C,F,word,Function.comp_def] using
        full_input_variation (fun i => p (x i).2) (fun i => q (x i).1) hk (fun i a => hq (x i).1 a)
    · simp_all
  refine (Probe.mono _ hp).trans ?_
  rw [Probe.scale]
  have hG := selected_prior_tail (n:=n) m A F (fun z => hU z.1)
    (fun z => sum_nonneg (fun _ _ => sq_nonneg _)) T
  have hC : 0≤C := by
    have h := floorPrice_nn k
    unfold C
    positivity
  refine (mul_le_mul_of_nonneg_left hG hC).trans_eq ?_
  have hU' : avg m A = avg u U := (avg_disintegration u v (fun d _ => U d)).trans (by simp)
  have hF : avg m F = inputDefect u v q p := avg_disintegration u v (fun d x => normChange (p x) (q d))
  rw [hU',hF]
  unfold C
  ring

end Response.ERLower

#print axioms Response.ERLower.full_cavity_variation
#print axioms Response.ERLower.bad_prior_variation
