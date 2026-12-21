module

public import Response.ERLower.AvailableSecond
public import Response.ERLower.ProductVariance
@[expose] public section

/-! Independent exterior responses have exact multiplicative second
moments, even for a biased finite posterior law. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel

variable {k : ℕ} {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

theorem iid_prod_expect (μ : Probe.Law X) (f : I → X → ℝ) :
    avg (iid μ I) (fun x => ∏ i,f i (x i)) = ∏ i,avg μ (f i) := by
  unfold avg
  simp only [iid,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ.w x*f i x)).symm

theorem A_prod (ps : List (Letter k)) (a : Fin k) :
    Channel.A ps a = (ps.map (fun p => 1-p.p a)).prod := by
  induction ps with
  | nil => simp [Channel.A,E]
  | cons p ps ih => rw [hit_append,ih]; rfl

theorem both_prod (ps : List (Letter k)) {a b : Fin k} (hab : a≠b) :
    Both ps a b = (ps.map (fun p => 1-p.p a-p.p b)).prod := by
  induction ps with
  | nil => simp [Both,E,doubleHit]
  | cons p ps ih => rw [both_append p ps hab,ih]; rfl

theorem A_second_exact (n : ℕ) (μ : Probe.Law X) (Q : X → Letter k) (a : Fin k) :
    avg (iid μ (Fin n)) (fun x => (Channel.A (List.ofFn (Q ∘ x)) a)^2) =
      (avg μ (fun x => (1-(Q x).p a)^2))^n := by
  have h (x : Fin n → X) : (Channel.A (List.ofFn (Q ∘ x)) a)^2 =
      ∏ i,(1-(Q (x i)).p a)^2 := by
    simp only [A_prod,List.map_ofFn,List.prod_ofFn,Function.comp_apply,Finset.prod_pow]
  rw [show (fun x => (Channel.A (List.ofFn (Q ∘ x)) a)^2) =
      (fun x => ∏ i,(1-(Q (x i)).p a)^2) from funext h]
  rw [iid_prod_expect (I:=Fin n) μ (fun _ x => (1-(Q x).p a)^2),prod_const,card_univ,Fintype.card_fin]

theorem both_second_exact (n : ℕ) (μ : Probe.Law X) (Q : X → Letter k)
    {a b : Fin k} (hab : a≠b) :
    avg (iid μ (Fin n)) (fun x => (Both (List.ofFn (Q ∘ x)) a b)^2) =
      (avg μ (fun x => (1-(Q x).p a-(Q x).p b)^2))^n := by
  have h (x : Fin n → X) : (Both (List.ofFn (Q ∘ x)) a b)^2 =
      ∏ i,(1-(Q (x i)).p a-(Q (x i)).p b)^2 := by
    simp only [both_prod _ hab,List.map_ofFn,List.prod_ofFn,Function.comp_apply,Finset.prod_pow]
  rw [show (fun x => (Both (List.ofFn (Q ∘ x)) a b)^2) =
      (fun x => ∏ i,(1-(Q (x i)).p a-(Q (x i)).p b)^2) from funext h]
  rw [iid_prod_expect (I:=Fin n) μ (fun _ x => (1-(Q x).p a-(Q x).p b)^2),prod_const,card_univ,Fintype.card_fin]

theorem first_letter_factor (μ : Probe.Law X) (Q : X → Letter k)
    {a : Fin k} {p σ : ℝ}
    (hp : p ≤ avg μ (fun x => (Q x).p a))
    (hσ : avg μ (fun x => ((Q x).p a)^2) ≤ σ) :
    avg μ (fun x => (1-(Q x).p a)^2) ≤ 1-2*p+σ := by
  have h (x : X) : (1-(Q x).p a)^2 = 1-2*(Q x).p a+((Q x).p a)^2 := by ring
  simp_rw [h,Probe.add,avg_sub,avg_const,Probe.scale]
  linarith

theorem second_letter_factor (μ : Probe.Law X) (Q : X → Letter k)
    {a b : Fin k} {p σ : ℝ}
    (ha : p ≤ avg μ (fun x => (Q x).p a))
    (hb : p ≤ avg μ (fun x => (Q x).p b))
    (hσa : avg μ (fun x => ((Q x).p a)^2) ≤ σ)
    (hσb : avg μ (fun x => ((Q x).p b)^2) ≤ σ) :
    avg μ (fun x => (1-(Q x).p a-(Q x).p b)^2) ≤ 1-4*p+4*σ := by
  have h (x : X) : (1-(Q x).p a-(Q x).p b)^2 ≤
      1-2*(Q x).p a-2*(Q x).p b+2*((Q x).p a)^2+2*((Q x).p b)^2 := by
    nlinarith only [sq_nonneg ((Q x).p a-(Q x).p b)]
  apply (Probe.mono μ h).trans
  simp_rw [Probe.add,avg_sub,avg_const,Probe.scale]
  linarith

theorem A_second_exponential (n : ℕ) (μ : Probe.Law X) (Q : X → Letter k)
    {a : Fin k} {p σ : ℝ} (hp : p ≤ avg μ (fun x => (Q x).p a))
    (hσ : avg μ (fun x => ((Q x).p a)^2) ≤ σ) :
    avg (iid μ (Fin n)) (fun x => (Channel.A (List.ofFn (Q ∘ x)) a)^2) ≤
      exp ((n:ℝ)*(-2*p+σ)) := by
  rw [A_second_exact]
  have h := first_letter_factor μ Q hp hσ
  have hh := add_one_le_exp (-2*p+σ)
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ (Probe.nonneg μ (fun _ => sq_nonneg _))
    (by linarith only [h,hh]) _

theorem both_second_exponential (n : ℕ) (μ : Probe.Law X) (Q : X → Letter k)
    {a b : Fin k} (hab : a≠b) {p σ : ℝ}
    (ha : p ≤ avg μ (fun x => (Q x).p a))
    (hb : p ≤ avg μ (fun x => (Q x).p b))
    (hσa : avg μ (fun x => ((Q x).p a)^2) ≤ σ)
    (hσb : avg μ (fun x => ((Q x).p b)^2) ≤ σ) :
    avg (iid μ (Fin n)) (fun x => (Both (List.ofFn (Q ∘ x)) a b)^2) ≤
      exp ((n:ℝ)*(-4*p+4*σ)) := by
  rw [both_second_exact _ μ Q hab]
  have h := second_letter_factor μ Q ha hb hσa hσb
  have hh := add_one_le_exp (-4*p+4*σ)
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ (Probe.nonneg μ (fun _ => sq_nonneg _))
    (by linarith only [h,hh]) _

end Response.ERLower
#print axioms Response.ERLower.A_second_exponential
#print axioms Response.ERLower.both_second_exponential
