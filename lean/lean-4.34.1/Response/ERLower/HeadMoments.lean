module

public import Response.ERLower.LowNumerator
public import Response.ERLower.Calibration
@[expose] public section

/-! Sector estimates averaged over the actual independent exterior. The two
head letters are arbitrary; in the application they share a prior. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {X : Type} [Fintype X] {k : ℕ}

theorem avg_finset_sum' {Y : Type} (s : Finset Y) (μ : Probe.Law X) (f : X → Y → ℝ) :
    avg μ (fun x => ∑ y ∈ s,f x y) = ∑ y ∈ s,avg μ (fun x => f x y) := by
  unfold avg
  simp only [mul_sum]
  exact sum_comm

theorem exterior_second_rows (n : ℕ) (μ : Probe.Law X) (Q : X → Letter k)
    {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ a b,a≠b → avg (iid μ (Fin n))
      (fun x => (Both (List.ofFn (Q ∘ x)) a b)^2) ≤ w) :
    avg (iid μ (Fin n)) (fun x => ∑ a,(secondRow (List.ofFn (Q ∘ x)) a)^2) ≤
       (k:ℝ)^3*w := by
  have hpt (ps : List (Letter k)) (a : Fin k) :
      (secondRow ps a)^2 ≤ (k:ℝ)*(∑ b ∈ univ.erase a,(Both ps a b)^2) := by
    unfold secondRow
    have hc := sum_mul_sq_le_sq_mul_sq (univ.erase a) (fun _ : Fin k => (1:ℝ)) (Both ps a)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul] at hc
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    have hN : (univ.erase a).card ≤ k := by simpa using (card_le_univ (univ.erase a))
    simpa using (show ((univ.erase a).card:ℝ) ≤ k by exact_mod_cast hN)
  rw [avg_finite_sum]
  have ht (a : Fin k) :
      avg (iid μ (Fin n)) (fun x => (secondRow (List.ofFn (Q ∘ x)) a)^2) ≤ (k:ℝ)^2*w := by
    refine (Probe.mono _ (fun x => hpt (List.ofFn (Q ∘ x)) a)).trans ?_
    rw [Probe.scale,avg_finset_sum']
    have hb : (∑ b ∈ univ.erase a,avg (iid μ (Fin n))
          (fun x => (Both (List.ofFn (Q ∘ x)) a b)^2)) ≤ (k:ℝ)*w := by
      have hb' := sum_le_sum (s:=univ.erase a)
        (fun b hb => h a b (Ne.symm (ne_of_mem_erase hb)))
      rw [sum_const,nsmul_eq_mul] at hb'
      refine hb'.trans (mul_le_mul_of_nonneg_right ?_ hw)
      have hN : (univ.erase a).card ≤ k := by simpa using (card_le_univ (univ.erase a))
      exact_mod_cast hN
    calc
      _ ≤ (k:ℝ)*((k:ℝ)*w) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hsum := sum_le_sum (s:=univ) (fun a _ => ht a)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ,mul_assoc,mul_left_comm] using hsum

theorem averaged_head_Z (n : ℕ) (μ : Probe.Law X) (Q : X → Letter k)
    {t : ℝ} (h : ∀ a, avg (iid μ (Fin n))
      (fun x => (Channel.A (List.ofFn (Q ∘ x)) a)^2) ≤ t) (p q : Letter k) :
    avg (iid μ (Fin n)) (fun x =>
      (Channel.Z (p::List.ofFn (Q ∘ x))-Channel.Z (q::List.ofFn (Q ∘ x)))^2) ≤
        ((k:ℝ)*t)*normChange p q := by
  refine (Probe.mono _ (fun x => Z_change_square (List.ofFn (Q ∘ x)) p q)).trans ?_
  rw [Probe.scale,avg_finite_sum]
  have hsum := sum_le_sum (s:=univ) (fun a _ => h a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [mul_comm ((k:ℝ)*t)]
  exact mul_le_mul_of_nonneg_left hsum (sum_nonneg fun _ _ => sq_nonneg _)

theorem averaged_head_raw (n : ℕ) (μ : Probe.Law X) (Q : X → Letter k)
    {t w : ℝ} (hw : 0 ≤ w)
    (ht : ∀ a, avg (iid μ (Fin n))
      (fun x => (Channel.A (List.ofFn (Q ∘ x)) a)^2) ≤ t)
    (hs : ∀ a b,a≠b → avg (iid μ (Fin n))
      (fun x => (Both (List.ofFn (Q ∘ x)) a b)^2) ≤ w) (p q : Letter k) :
    avg (iid μ (Fin n)) (fun x =>
      (∑ a,(Channel.X (p::List.ofFn (Q ∘ x)) a-Channel.X (q::List.ofFn (Q ∘ x)) a)^2) +
      (Wild (p::List.ofFn (Q ∘ x))-Wild (q::List.ofFn (Q ∘ x)))^2) ≤
        (2*t+3*(k:ℝ)^3*w)*normChange p q := by
  refine (Probe.mono _ (fun x => XWild_change_square (List.ofFn (Q ∘ x)) p q)).trans ?_
  simp only [Probe.add,Probe.scale,avg_finite_sum]
  have hw' := exterior_second_rows n μ Q hw hs
  rw [avg_finite_sum] at hw'
  have hd : (∑ a,(p.p a-q.p a)^2*avg (iid μ (Fin n))
      (fun x => (Channel.A (List.ofFn (Q ∘ x)) a)^2)) ≤ normChange p q*t := by
    unfold normChange
    rw [sum_mul]
    exact sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ht a) (sq_nonneg _))
  have hp : 0 ≤ normChange p q := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2)
  have h₂ := mul_le_mul_of_nonneg_left hw' (show 0≤3*normChange p q by positivity)
  nlinarith only [h₁,h₂]

end Response.ERLower

#print axioms Response.ERLower.averaged_head_raw
#print axioms Response.ERLower.averaged_head_Z
