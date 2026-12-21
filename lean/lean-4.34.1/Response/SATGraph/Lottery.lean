module

public import Response.SATGraph.Puncture
@[expose] public section

/-!
# The role is a uniformly selected actual hole

A uniformly sampled *potential* port is substituted only after
conditioning on an actual hole and multiplying by the deterministic
inverse hole density. It is not an extra independent port.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Slate
open Sum Bipartite
variable {A X D : Type} [Fintype A] [Fintype X] [Fintype D]
    {n m H H' m' b : ℕ} {d d' : ℝ}

def location : Ports n b → Slot n b := Sum.elim id id

theorem locate_nominate (c : Bool) (p : Slot n b) :
    location (nominate c p) = p := by cases c <;> rfl

theorem nominate_locate {c : Bool} {p : Ports n b} (h : side p = c) :
    nominate c (location p) = p := by
  subst c
  cases p <;> rfl

def holes (G : Graph (Ports n b)) (c : Bool) :
    {p : Slot n b // Graph.hole G (nominate c p)} ≃ Open G c where
  toFun p := ⟨nominate c p.val,side_nominate _ _,p.property⟩
  invFun z := ⟨location z.val,by rw [nominate_locate z.property.1]; exact z.property.2⟩
  left_inv p := Subtype.ext (locate_nominate _ _)
  right_inv z := Subtype.ext (nominate_locate z.property.1)

variable [NeZero n] [NeZero b]

def lottery (G : Graph (Ports n b)) (c : Bool) : Probe.Law (Slot n b) :=
  if _h : Nonempty (Open G c) then
    push (uniform (Open G c)) (fun z => location z.val)
  else uniform _

theorem lottery_number [NeZero H] (G : Graph (Ports n b)) (c : Bool)
    (e : Fin H ≃ Open G c) (F : Slot n b → ℝ) :
    avg (lottery G c) F = avg (uniform (Fin H)) fun i => F (location (e i).val) := by
  let : Nonempty (Open G c) := ⟨e 0⟩
  rw [lottery,dite_eq_left (show Nonempty (Open G c) from inferInstance),avg_push]
  symm
  unfold avg
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [uniform,Fintype.card_congr e]

theorem lottery_size [NeZero H] (G : Graph (Ports n b)) (c : Bool)
    (h : Fintype.card (Open G c) = H) (F : Slot n b → ℝ) :
    avg (lottery G c) F = ((n*b:ℕ):ℝ)/H * avg (uniform _) fun p =>
      if Graph.hole G (nominate c p) then F p else 0 := by
  let P := fun p : Slot n b => Graph.hole G (nominate c p)
  let e := holes G c
  let : Nonempty (Open G c) := Fintype.card_pos_iff.mp (by rw [h]; exact NeZero.pos _)
  rw [lottery,dite_eq_left (show Nonempty (Open G c) from inferInstance),avg_push]
  have he : ∑ y : Open G c, F (location y.val) =
      ∑ p, if P p then F p else 0 := by
    rw [← sum_filter,sum_subtype (p:=P) _ (by simp)]
    exact (Fintype.sum_equiv e _ _ (fun p => congrArg F (locate_nominate c p.val).symm)).symm
  unfold avg
  simp only [uniform,h,Slot,Fintype.card_prod,Fintype.card_fin,← mul_sum,he]
  change (H:ℝ)⁻¹ * (∑ p, if P p then F p else 0) =
    ((n*b:ℕ):ℝ) / H * (((n*b:ℕ):ℝ)⁻¹ * (∑ p, if P p then F p else 0))
  have h₁ : ((n*b:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  field_simp

namespace Garden
variable {M : Garden A X D b} (B : M.Safe n m H d) (C : M.Safe (n+1) m' H' d')
    (hd : m' = m + (b+b-1)) {q δ η : ℝ} [NeZero H']

def marked (c : Bool) (F : Slot (n+1) b → (Fin (n+1) → X) → Graph (Ports (n+1) b) → ℝ) :=
  avg (stage C).prior fun u =>
    avg (lottery ((stage C).state u).adj c) fun p =>
      F p ((stage C).raw u) ((stage C).state u).adj

def trial (B : M.Safe n m H d) (C : M.Safe (n+1) m' H' d') (hd : m' = m + (b+b-1)) (c : Bool)
    (F : Slot (n+1) b → (Fin (n+1) → X) → Graph (Ports (n+1) b) → ℝ) :=
  avg (uniform (Slot (n+1) b)) fun p =>
    (split B C hd p.1 (p.2,c)).inserted (fun z x => F p (expand p.1 x z))

omit [Fintype D] [NeZero n] in
theorem lottery_compare (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (t : HoleTariff M.p ((n+1)*b) m' H' (b+b-1) d' η δ)
    (c : Bool)
    (F : Slot (n+1) b → (Fin (n+1) → X) → Graph (Ports (n+1) b) → ℝ)
    (hF : ∀ i x G, |F i x G| ≤ 1) :
    |marked C c F - trial B C hd c F| ≤ (stage B).stipend (stage C) (b+b-1) q η δ := by
  rw [marked,trial]
  simp only [lottery_size _ _ ((stage C).open_count _ _),Probe.scale]
  rw [Probe.swap,← Probe.scale]
  refine (abs_avg_sub _ _ _).trans (le_trans (Probe.mono _ (g:=fun _ =>
    (stage B).stipend (stage C) (b+b-1) q η δ) ?_) (avg_const _ _).le)
  intro p
  have h := marked_delete B C hd h₀ hp t p.1 (p.2,c)
    (fun z x => F p (expand p.1 x z)) (fun _ _ _ => hF _ _ _)
  have he : (split B C hd p.1 (p.2,c)).original (fun z x => F p (expand p.1 x z)) =
      avg (stage C).prior (fun u => if Graph.hole ((stage C).state u).adj (nominate c p) then
        F p ((stage C).raw u) ((stage C).state u).adj else 0) := by
    unfold Stage.Split.original
    apply congrArg (avg _)
    funext u
    simp only [split,restore,marked_tip,Pairing.Hole,Graph.hole]
    split_ifs
    · rename_i hh
      exact (ite_eq_left hh).symm
    · rename_i hh
      exact (ite_eq_right hh).symm
  rw [he] at h
  exact h

end Garden
end Slate

end Response.SATGraph
