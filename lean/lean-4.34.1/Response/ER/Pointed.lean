module

public import Response.ER.Observe
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B I : Type} [Fintype Ω] (μ : Probe.Law Ω)
  [DecidableEq A] [DecidableEq B] [Fintype I] [Nonempty I] [DecidableEq I]

def pointed (I : Type) [Fintype I] [Nonempty I] : Probe.Law (I × Ω) where
  w z := μ.w z.2 / Fintype.card I
  nonneg z := div_nonneg (μ.nonneg _) (by positivity)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_div,μ.total,sum_const,card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ (by positivity)

def indexed (Y : I → Ω → B) (p : I × Ω) := (p.1,Y p.1 p.2)
def pick (X : I → Ω → A) (p : I × Ω) := X p.1 p.2

theorem prob_index (Y : I → Ω → B) (i : I) (b : B) :
    prob (pointed μ I) (indexed Y) (i,b) = prob μ (Y i) b / Fintype.card I := by
  simp only [prob,pointed,indexed,Fintype.sum_prod_type,Prod.mk.injEq,ite_and]
  rw [sum_eq_single i]
  · simp [sum_div,ite_div]
  · intro j _ hj; simp [hj]
  simp

theorem prob_pick (X : I → Ω → A) (Y : I → Ω → B) (i : I) (a : A) (b : B) :
    prob (pointed μ I) (both (pick X) (indexed Y)) (a,i,b) =
      prob μ (both (X i) (Y i)) (a,b) / Fintype.card I := by
  rw [← prob_index μ (fun j => both (X j) (Y j)) i (a,b)]
  simp only [prob,both,pick,indexed,Prod.mk.injEq]
  apply sum_congr rfl
  intro w _
  congr 1
  apply propext
  tauto

theorem cond_pick (X : I → Ω → A) (Y : I → Ω → B) :
    cond (pointed μ I) (pick X) (indexed Y) =
      (∑ i, cond μ (X i) (Y i)) / Fintype.card I := by
  simp only [cond_as_log,avg]
  rw [Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro w _
  rw [show pick X (i,w) = X i w from rfl,
    show indexed Y (i,w) = (i,Y i w) from rfl,prob_pick,prob_index,
    div_div_div_cancel_right₀ (by positivity : (Fintype.card I:ℝ) ≠ 0)]
  exact div_mul_eq_mul_div _ _ _

theorem cond_partition {C : Type} [DecidableEq C] (W : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (h : ∀ i j, Y i = Y j ↔ Z i = Z j) : cond μ W Y = cond μ W Z := by
  rw [cond,cond,invariant μ Y Z h,invariant μ (both W Y) (both W Z)]
  intros; simp only [both,Prod.mk.injEq,h]
end Response.ER.Info

end
open Finset Equiv
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B C : Type} [Fintype Ω] (μ : Probe.Law Ω)
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def Same (X : Ω → A) (Y : Ω → B) := ∀ i j, X i = X j ↔ Y i = Y j

theorem reverse_H (X : Ω → A) (Y : Ω → B) (e : Perm Ω)
    (he : ∀ i, μ.w (e i) = μ.w i) (h : Same X (Y ∘ e)) :
    H μ X = H μ Y := by
  rw [invariant μ X (Y ∘ e) h,H,H,avg,avg]
  conv_rhs => rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  simp only [he,Function.comp_apply,prob]
  conv_rhs => rw [← Equiv.sum_comp e]
  simp only [he]

theorem reverse_drop {D E F : Type} [DecidableEq D] [DecidableEq E] [DecidableEq F]
    (W : Ω → A) (Y : Ω → B) (X : Ω → C)
    (U : Ω → D) (V : Ω → E) (Z : Ω → F) (e : Perm Ω)
    (he : ∀ i, μ.w (e i) = μ.w i) (hW : Same W (U ∘ e))
    (hY : Same Y (V ∘ e)) (hX : Same X (Z ∘ e)) :
    drop μ W Y X = drop μ U V Z := by
  simp only [drop,cond]
  congr 2 <;> apply reverse_H μ _ _ e he <;>
    intro i j <;> simp only [both,Function.comp_apply,Prod.mk.injEq] <;>
    simp only [Same,Function.comp_apply] at hW hY hX <;> simp only [hW,hY,hX]
end Response.ER.Info
