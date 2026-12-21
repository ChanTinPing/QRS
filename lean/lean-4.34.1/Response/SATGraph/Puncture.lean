module

public import Response.SATGraph.MarkedStage
public import Response.SATGraph.Garden
@[expose] public section

/-!
# Removing the block containing any designated physical port
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Slate
open Sum Bipartite
variable {A X D : Type} [Fintype A] [Fintype X] [Fintype D]
    {n m H H' m' b s : ℕ} {d d' : ℝ}

def nominate (c : Bool) (p : Slot n b) : Ports n b :=
  if c then inr p else inl p

theorem side_nominate (c : Bool) (p : Slot n b) : side (nominate c p) = c := by
  cases c <;> rfl

theorem nominate_inj (c : Bool) : Function.Injective (nominate (n:=n) (b:=b) c) := by
  cases c <;> exact fun p q h => by simpa [nominate] using h

def puncture (b : ℕ) [NeZero b] (a : At b) : (Fin (b+b-1) ⊕ Unit) ≃ Fin (b+b) :=
  let u : (Fin (b+b-1) ⊕ Unit) ≃ Fin (b+b) := Fintype.equivOfCardEq (by
    have := NeZero.ne b
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega)
  u.trans (Equiv.swap (u (inr ())) (layout b a))

variable [NeZero b]

theorem puncture_tip (a : At b) : puncture b a (inr ()) = layout b a := by
  simp [puncture]

def markedSites (i : Fin (n+1)) (a : At b) :
    ((Ports n b ⊕ Fin (b+b-1)) ⊕ Unit) ≃ Ports (n+1) b :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (puncture b a)).trans
    (includeSlot (layout b) i))

theorem marked_tip (c : Bool) (p : Slot (n+1) b) :
    markedSites p.1 (p.2,c) (inr ()) = nominate c p := by
  change includeSlot (layout b) p.1 (inr (puncture b (p.2,c) (inr ()))) = _
  rw [puncture_tip]
  change (ports _ _).symm (p.1,(layout b).symm (layout b (p.2,c))) = _
  rw [Equiv.symm_apply_apply]
  cases c <;> rfl

namespace Garden

variable (M : Garden A X D b)

def omitAt (a : At b) (x : X) (j : Fin (b+b-1)) :=
  bundle (layout b) M.left M.right x (puncture b a (inl j))

def tip (a : At b) (x : X) :=
  bundle (layout b) M.left M.right x (puncture b a (inr ()))

omit [Fintype D] in
theorem tip_eq (a : At b) (x : X) :
    M.tip a x = (a.2, if a.2 then M.right x a.1 else M.left x a.1) := by
  simp [tip,puncture_tip,bundle]

variable {M} (B : M.Safe n m H d) (C : M.Safe (n+1) m' H' d')
    (hd : m' = m + (b+b-1))

def split (B : M.Safe n m H d) (C : M.Safe (n+1) m' H' d')
    (hd : m' = m + (b+b-1)) (i : Fin (n+1)) (a : At b) :
    (stage B).Split (stage C) X (b+b-1) where
  fresh := M.q
  drop := take i
  load x := x i
  request := M.omitAt a
  free := M.tip a
  shape := markedSites i a
  prior := rfl
  dim := hd
  factor := fresh_iid M.q i
  agree := by
    intro w t
    change col (book M.left w) (book M.right w)
      (includeSlot (layout b) i ((Equiv.sumCongr (Equiv.refl _) (puncture b a))
        ((Equiv.sumAssoc _ _ _) t))) = _
    rw [placed]
    rcases t with (j|j)|⟨⟩ <;> rfl

variable {q δ η : ℝ}
omit [Fintype D] in
theorem marked_delete (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (t : HoleTariff M.p ((n+1)*b) m' H' (b+b-1) d' η δ)
    (i : Fin (n+1)) (a : At b)
    (F : (Fin n → X) → X → Graph (Ports (n+1) b) → ℝ)
    (hF : ∀ z x G, |F z x G| ≤ 1) :
    |(((n+1)*b:ℕ):ℝ)/H' * (split B C hd i a).original F -
      (split B C hd i a).inserted F| ≤ (stage B).stipend (stage C) (b+b-1) q η δ := by
  exact (split B C hd i a).compare h₀ hp (fun _ h => h) (by rw [Fintype.card_fin]; exact t) F hF

end Garden
end Slate

end Response.SATGraph
