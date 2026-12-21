module

public import Response.ER.Iid
@[expose] public section

/-! Heterogeneous finite-product Efron--Stein, by retaining the
same coordinate indices after each exact integration. The kernel
allows a different posterior law at each already disclosed prior. -/

open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
section Product
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (m : I → Probe.Law X)

def tensor : Probe.Law (I → X) where
  w a := ∏ i,(m i).w (a i)
  nonneg a := prod_nonneg (fun _ _ => (m _).nonneg _)
  total := by rw [← Fintype.prod_sum (fun i : I => (m i).w)]; simp [(m _).total]

theorem tensor_refresh (i : I) (f : (I → X) → ℝ) :
    avg (tensor m) f = avg (tensor m) (fun a => avg (m i) (fun x => f (Function.update a i x))) := by
  symm
  rw [Probe.swap (tensor m) (m i)]
  symm
  let T (p : X × (I → X)) := (p.2 i, Function.update p.2 i p.1)
  have hT : Function.Involutive T := by rintro ⟨x,a⟩; simp [T]
  have he (a : I → X) (x : X) :
      (m i).w (a i) * (tensor m).w (Function.update a i x) = (m i).w x * (tensor m).w a := by
    simp only [tensor]
    rw [← Finset.mul_prod_erase _ _ (mem_univ i),← Finset.mul_prod_erase _ (fun j => (m j).w (a j))
        (mem_univ i),Function.update_self]
    have h : (∏ j ∈ univ.erase i, (m j).w (Function.update a i x j)) =
        ∏ j ∈ univ.erase i, (m j).w (a j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [h,mul_left_comm]
  let g (p : X × (I → X)) := (m i).w p.1 * ((tensor m).w p.2 * f p.2)
  have h := Equiv.sum_comp hT.toPerm g
  have hl : ∑ p,g p = avg (tensor m) f := by
    rw [Fintype.sum_prod_type]
    simp only [g,← mul_sum,← sum_mul,(m i).total,one_mul,avg]
  rw [← hl,← h,Fintype.sum_prod_type]
  simp only [avg,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  change (m i).w (a i) * ((tensor m).w (Function.update a i x) * _) = _
  rw [← mul_assoc,he,mul_assoc]
  rfl

end Product

section Var
variable {X : Type} [Fintype X]

theorem avg_sub (μ : Probe.Law X) (f g : X → ℝ) :
    avg μ (fun x => f x-g x) = avg μ f-avg μ g := by
  simp only [avg,mul_sub,sum_sub_distrib]

def finiteVar (μ : Probe.Law X) (f : X → ℝ) :=
  avg μ (fun x => (f x)^2)-(avg μ f)^2

theorem finiteVar_centered (μ : Probe.Law X) (f : X → ℝ) :
    finiteVar μ f = avg μ (fun x => (f x-avg μ f)^2) := by
  have h (x : X) : (f x-avg μ f)^2 = (f x)^2-2*avg μ f*f x+(avg μ f)^2 := by ring
  simp_rw [h,Probe.add,avg_sub,Probe.avg_const,Probe.scale]
  unfold finiteVar
  ring

theorem finite_jensen (μ : Probe.Law X) (f : X → ℝ) :
    (avg μ f)^2 ≤ avg μ (fun a => (f a)^2) := by
  apply sub_nonneg.mp
  change 0 ≤ finiteVar μ f
  rw [finiteVar_centered]
  exact Probe.nonneg μ (fun _ => sq_nonneg _)

end Var

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (m : I → Probe.Law X)

def integrateAt (i : I) (f : (I → X) → ℝ) (a : I → X) :=
  avg (m i) (fun x => f (Function.update a i x))

def effectAt (i : I) (f : (I → X) → ℝ) :=
  avg (tensor m) (fun a => avg (m i) (fun x => (f a-f (Function.update a i x))^2))

omit [Fintype I] in
theorem integrateAt_update (i : I) (f : (I → X) → ℝ) (a : I → X) (x : X) :
    integrateAt m i f (Function.update a i x) = integrateAt m i f a := by simp [integrateAt]

theorem effect_eq (i : I) (f : (I → X) → ℝ) :
    effectAt m i f / 2 = avg (tensor m) (fun a => (f a)^2) -
      avg (tensor m) (fun a => (integrateAt m i f a)^2) := by
  let T := tensor m
  let g := integrateAt m i f
  have e (a : I → X) :
      avg (m i) (fun x => (f a-f (Function.update a i x))^2) =
        (f a)^2-2*f a*g a+integrateAt m i (fun a => (f a)^2) a := by
    have e' (x : X) : (f a-f (Function.update a i x))^2 =
      (f a)^2-(2*f a)*f (Function.update a i x)+(f (Function.update a i x))^2 := by ring
    simp_rw [e',Probe.add,avg_sub,avg_const,Probe.scale]
    rfl
  have ew : avg T (fun a => f a*g a) = avg T (fun a => (g a)^2) := by
    have h := tensor_refresh m i (fun a => f a*g a)
    simp_rw [show ∀ a x, g (Function.update a i x) = g a from integrateAt_update m i f] at h
    simp_rw [scale_right] at h
    change _ = avg T (fun a => integrateAt m i f a * g a) at h
    simpa [g,sq] using h
  have hf := tensor_refresh m i (fun a => (f a)^2)
  change avg T _ = avg T (integrateAt m i (fun a => (f a)^2)) at hf
  have hG : effectAt m i f = avg T (fun a => (f a)^2-2*f a*g a+
      integrateAt m i (fun a => (f a)^2) a) := congrArg (avg T) (funext e)
  rw [hG,Probe.add,avg_sub]
  rw [show (fun a => 2*f a*g a) = (fun a => 2*(f a*g a)) by funext a; ring,Probe.scale,ew,← hf]
  ring

theorem variance_step (i : I) (f : (I → X) → ℝ) :
    finiteVar (tensor m) f =
      finiteVar (tensor m) (integrateAt m i f)+effectAt m i f/2 := by
  unfold finiteVar
  rw [effect_eq m i f]
  have he := tensor_refresh m i f
  change avg (tensor m) f = avg (tensor m) (integrateAt m i f) at he
  rw [← he]
  ring

omit [Fintype X] [Fintype I] in
theorem update_commute (a : I → X) {i j : I} (h : i≠j) (x y : X) :
    Function.update (Function.update a i x) j y =
      Function.update (Function.update a j y) i x := by
  funext t
  by_cases h₁ : t=i
  · subst t; simp [Function.update_of_ne h]
  by_cases h₂ : t=j
  · subst t; simp [Function.update_of_ne (Ne.symm h)]
  simp [Function.update_of_ne h₁,Function.update_of_ne h₂]

theorem effect_after_integrate {i j : I} (hij : i≠j) (f : (I → X) → ℝ) :
    effectAt m j (integrateAt m i f) ≤ effectAt m j f := by
  unfold effectAt
  have h (a : I → X) (y : X) :
      (integrateAt m i f a - integrateAt m i f (Function.update a j y))^2 ≤
        avg (m i) (fun x => (f (Function.update a i x) -
          f (Function.update (Function.update a i x) j y))^2) := by
    unfold integrateAt
    rw [← avg_sub]
    simp_rw [← update_commute a hij]
    exact finite_jensen (m i) _
  apply (Probe.mono _ (fun a => Probe.mono _ (h a))).trans
  apply le_of_eq
  have he (a : I → X) : avg (m j) (fun y => avg (m i) (fun x =>
      (f (Function.update a i x)-f (Function.update (Function.update a i x) j y))^2)) =
      avg (m i) (fun x => avg (m j) (fun y =>
      (f (Function.update a i x)-f (Function.update (Function.update a i x) j y))^2)) :=
    Probe.swap _ _ _
  simp_rw [he]
  exact (tensor_refresh m i (fun a => avg (m j) (fun y => (f a-f (Function.update a j y))^2))).symm

theorem variance_tensor (S : Finset I) (f : (I → X) → ℝ)
    (hf : ∀ a b, (∀ i ∈ S,a i=b i) → f a=f b) :
    finiteVar (tensor m) f ≤ (∑ i ∈ S,effectAt m i f)/2 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hn : Nonempty (I → X) := by
      by_contra! he
      have h := (tensor m).total
      simp at h
    obtain ⟨a⟩ := hn
    have he : f = fun _ => f a := funext fun b => hf b a (by simp)
    rw [he]
    simp only [finiteVar,avg_const,sub_self,Finset.sum_empty,zero_div,le_refl]
  | @insert i S hi ih =>
    let g := integrateAt m i f
    have he (a b : I → X) (hab : ∀ j ∈ S,a j=b j) : g a=g b := by
      unfold g integrateAt
      apply congrArg (avg (m i))
      funext x
      apply hf
      intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; simp
      · have hn : j≠i := fun z => hi (z ▸ h)
        simp only [Function.update_of_ne hn,hab j h]
    have h₁ := ih g he
    have h₂ : (∑ j ∈ S,effectAt m j g) ≤ ∑ j ∈ S,effectAt m j f :=
      sum_le_sum (fun j hj => effect_after_integrate m (i:=i) (j:=j) (fun h => hi (h.symm ▸ hj)) f)
    rw [variance_step m i f,sum_insert hi]
    unfold g at h₁ h₂
    linarith

end Response.ERLower

#print axioms Response.ERLower.variance_tensor
