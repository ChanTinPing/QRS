module

public import Response.Regular.ChannelTails
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

def weighted (p : ℝ) (a b : Option C) (v : Labels C → ℝ)
    (x : Fin (n+1) → Option C) :=
  if gives x a then wordMass (plantedLetter C p) x *
    v (portPair (oneTail b x) (Fin.succ 0)) else 0

theorem expand (p : ℝ) (a b : Option C) (ok : allowed a b) (v : Labels C → ℝ) :
    (∑ x : Fin (n+2) → Option C, starLaw p x *
      (if portPair x 0 = (a,b) then v (portPair x (Fin.succ 0)) else 0)) =
      (∑ x : Fin (n+1) → Option C, weighted p a b v x) * plantedLetter C p b /
        Z p (Fintype.card C) (n+2) := by
  let e := Fin.consEquiv (fun _ : Fin (n+2) => Option C)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,sum_comm,sum_mul,sum_div]
  refine sum_congr rfl fun x _ => ?_
  have pt (y : Option C) :
      starLaw p (e (y,x)) * (if portPair (e (y,x)) 0 = (a,b) then
        v (portPair (e (y,x)) (Fin.succ 0)) else 0) =
      if y = b then weighted p a b v x * plantedLetter C p b /
        Z p (Fintype.card C) (n+2) else 0 := by
    change starLaw p (oneTail y x) * (if portPair (oneTail y x) 0 = (a,b) then
      v (portPair (oneTail y x) (Fin.succ 0)) else 0) = _
    have eq (a b : ℝ) (P : Prop) [Decidable P] : a*(if P then b else 0) = (if P then a else 0)*b := by split <;> simp
    rw [eq,collapse x a b y ok,ite_mul,zero_mul]
    by_cases h : y = b
    · subst y
      simp only [↓reduceIte,weighted]
      split <;> ring
    simp [h]
  simp only [pt,sum_ite_eq',mem_univ,↓reduceIte]

theorem conditional (g : FixedInput C (n+1) p) (a b : Option C) (ok : allowed a b)
    (v : Labels C → ℝ) :
    (Slot.step C (n+1) p *ᵥ v) (b,a) =
      (∑ x : Fin (n+1) → Option C, weighted p a b v x) /
        (Z p (Fintype.card C) (n+1) * plantedLetter C p a) := by
  rw [test v 0 (Fin.succ 0) (Fin.succ_ne_zero _).symm,Prod.swap_prod_mk,expand p a b ok,
    head_formula g.equation g.norm,ite_eq_left ((allowed_symmetric _ _).mpr ok),valid_step g.equation]
  have ha := g.letter a
  have hb := g.letter b
  have hp := g.qpos
  have hz := g.norm
  field_simp

end Response.Regular.Channel
