module

public import Response.SATGraph.Pivot
@[expose] public section

/-!
# Ordered visible repair edges are a projection of stitched incidences

The order of the marked repairs was used to earn a falling factorial.
Here it is retained when switching from one oriented edge set to the
unoriented incidence representation used by the pin comparison.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
open Pairing

namespace Pairing
variable {A S J K : Type} [Fintype S] [Fintype J] [Fintype K]
    {rev : A → A} {w : S → A} (P : Pairing rev w)
    (e : J × Bool ≃ K) (a : J → A)

def patch (F : Graph S × (J → S × S) → ℝ) :=
  if _h : Nonempty (Attachment P (asks rev a ∘ e.symm)) then
    avg (uniform (Attachment P (asks rev a ∘ e.symm))) fun d => F (Graph.stitch e P.adj d.old)
  else 0

omit [Fintype J] in
theorem patch_eq (F : Graph S × (J → S × S) → ℝ)
    [Nonempty (Attachment P (asks rev a ∘ e.symm))] :
    P.patch e a F = avg (uniform (Attachment P (asks rev a ∘ e.symm)))
      (fun d => F (Graph.stitch e P.adj d.old)) := by
  unfold patch
  split
  · rfl
  · contradiction

end Pairing

namespace Bipartite
variable {Z A Y L R I K : Type} [Fintype Z] [Fintype A] [Fintype Y] [Fintype L] [Fintype R]
  [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}

def front (G : Graph (L ⊕ R)) : Set (pairSpace L R) :=
  {z | G z.1 z.2 ∧ z.1.isLeft = true}

omit [Fintype L] [Fintype R] [Fintype A] in
theorem front_eq (l : L → A) (r : R → A) (P : Pairing flip (col l r)) :
    front P.adj = visible l r P := by
  ext z
  rcases z with ⟨a,b⟩
  cases a <;> simp [front,visible,col]

omit [Fintype A] [DecidableEq I] in
theorem pending_patch (l : L → A) (r : R → A) (P : Pairing flip (col l r))
    (e : I × Bool ≃ K) (v : I → A)
    (F : Set (pairSpace L R) → (I → pairSpace L R) → ℝ) :
    pending l r v P (fun G a => F G a) =
      P.patch e (request v) (fun z => F (front z.1) z.2) := by
  by_cases h : Nonempty (P.Order (request v))
  · let _ : Nonempty (Attachment P (asks flip (request v) ∘ e.symm)) :=
      h.map (P.recode e _)
    rw [pending_eq,patch_eq,mean_stitch P flip_flip e (request v) (fun z => F (front z.1) z.2)]
    simp only [front_eq l r]
  · have h' : ¬ Nonempty (Attachment P (asks flip (request v) ∘ e.symm)) :=
      fun e' => h (e'.map (P.recode e _).symm)
    simp [pending,patch,h,h']

variable (left : Z → L → A) (right : Z → R → A) (q : Probe.Law Z) (p : Probe.Law A)
    (P : Z × (Fin m → A) → Prop) (seen : Z → Y) (e : I × Bool ≃ K)

def smaller (F : Y × Graph (L ⊕ R) × (I → pairSpace L R) → ℝ) :=
  avg (after (sample q p (Fin m)) (keep P)) (fun z =>
    avg (uniform (Pool flip (col (left z.1) (right z.1))
      ((deck (left z.1) (right z.1)).deal (pile z.2) (compatible _ _)).stock))
      (fun T => avg (iid p I) (fun a =>
        T.val.patch e (request a) (fun v => F (seen z.1,v)))))

theorem keep_list
    (fit : ∀ z, P z → usable (left z.1) (right z.1) z.2 (Fintype.card I))
    (hp : bad (sample q p (Fin m)) P < 1)
    (law : Probe.Law (Y × Graph (L ⊕ R) × (I → pairSpace L R)))
    (mean : ∀ F, avg law F = smaller left right q p P seen e F) :
    Profile.entropy (repaired left right q p P fit hp seen) ≤ Profile.entropy law := by
  let f := fun z : (Y × Set (pairSpace L R)) × Ticket I (L ⊕ R) =>
    (z.1,(z.2 : I → pairSpace L R))
  let g := fun z : Y × Graph (L ⊕ R) × (I → pairSpace L R) =>
    ((z.1,front z.2.1),z.2.2)
  have he : push (repaired left right q p P fit hp seen) f = push law g := by
    apply law_ext
    intro F
    rw [avg_push,repair_view,avg_push,mean]
    unfold smaller
    apply congrArg (avg _)
    funext z
    apply congrArg (avg _)
    funext T
    apply congrArg (avg _)
    funext v
    exact pending_patch _ _ T.val e v (fun G a => F ((seen z.1,G),a))
  have h := entropy_push_le law g
  rw [← he,entropy_push_eq] at h
  · exact h
  intro a b _ _ hab
  have h₁ := congrArg Prod.fst hab
  have h₂ := congrArg Prod.snd hab
  exact Prod.ext h₁ (Function.Embedding.ext (congrFun h₂))

end Bipartite
end Response.SATGraph
