module

public import Response.Regular.PivotStock
public import Response.Regular.JoinedCounts
@[expose] public section

open Finset Response.ER.Profile
noncomputable section
namespace Response.Regular.Pivot
variable {X A : Type} [DecidableEq A] {n : ℕ} {ports : X → Fin (n+1) → A × A}
    {z : A} {ok : A → A → Prop}

def sign (u v : A × A) : ℤ :=
  (if u = v then 1 else 0) - (if u = v.swap then 1 else 0)

theorem spread {x : X} {a b : A} {t : Fin n → A}
    (law : ∀ i, ports x i = (a,(Fin.cons b t : Fin (n+1) → A) i)) (v : A × A) :
    portDiff ports Prod.swap v x = sign (a,b) v + ∑ i, sign (a,t i) v := by
  simp only [portDiff,letterCounts,hist_sum,law,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sign,sum_sub_distrib]
  ring

theorem signs (a z : A) (v : A × A) :
    sign (z,z) v = 0 ∧ sign (z,a) v = -sign (a,z) v := by
  have e : (z,a) = v.swap ↔ (a,z) = v := by
    cases v; simp [and_comm]
  have f : (a,z) = v.swap ↔ (z,a) = v := by
    cases v; simp [and_comm]
  have g : (z,z) = v.swap ↔ (z,z) = v := by
    cases v; simp [and_comm]
  simp only [sign,e,f,g,sub_self,neg_sub,true_and]

theorem basis_change (stock : Stock ports z ok)
    (left : ∀ a, ok z a) (right : ∀ a, ok a z)
    (a b : A) (good : ok a b) :
    ∃ x y u v : X, ∀ e, portDiff ports Prod.swap e x - portDiff ports Prod.swap e y -
      portDiff ports Prod.swap e u + portDiff ports Prod.swap e v = sign (a,b) e := by
  obtain ⟨t,_,g⟩ := stock a
  obtain ⟨s,_,h⟩ := stock z
  obtain ⟨x,hx⟩ := g b good
  obtain ⟨y,hy⟩ := g z (right a)
  obtain ⟨u,hu⟩ := h a (left a)
  obtain ⟨v,hv⟩ := h z (left z)
  refine ⟨x,y,u,v,fun e => ?_⟩
  rw [spread hx,spread hy,spread hu,spread hv,(signs a z e).1,(signs a z e).2]
  ring

theorem blank (stock : Stock ports z ok) (a : ok z z) :
    ∃ x : X, ∀ e, portDiff ports Prod.swap e x = 0 := by
  obtain ⟨t,h,g⟩ := stock z
  obtain ⟨x,hx⟩ := g z a
  exact ⟨x,fun e => by simp only [spread hx,h rfl,(signs z z e).1,sum_const_zero,add_zero]⟩

end Response.Regular.Pivot
