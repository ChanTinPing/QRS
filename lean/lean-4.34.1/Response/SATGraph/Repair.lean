module

public import Response.SATGraph.Fitted
@[expose] public section

/-!
# Accounting for a publicly listed suffix on the true iid sample

The exposure cost is paid only for named edges and for the actual
public coordinates. Hidden words and the ambient number of colourings do
not occur in the diameter. The condition used at the second stage need
not be invariant under permutations.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {X Y S T I : Type}

def markCode (code : Y → S → Bool) (x : Y × Set X) : S ⊕ X → Bool :=
  Sum.elim (code x.1) (fun a => decide (a ∈ x.2))

theorem markCode_injective {code : Y → S → Bool} (hi : Function.Injective code) :
    Function.Injective (markCode (X:=X) code) := by
  intro x y e
  apply Prod.ext
  · exact hi (funext fun i => congrFun e (Sum.inl i))
  · ext i
    have h : decide (i ∈ x.2) = decide (i ∈ y.2) := congrFun e (Sum.inr i)
    simpa using h

def orderedCode (code : Y → S → Bool) (x : Y × (I ↪ X)) : S ⊕ (I × X) → Bool :=
  Sum.elim (code x.1) (fun a => decide (x.2 a.1 = a.2))

theorem orderedCode_injective {code : Y → S → Bool} (hi : Function.Injective code) :
    Function.Injective (orderedCode (I:=I) (X:=X) code) := by
  intro x y e
  apply Prod.ext
  · exact hi (funext fun i => congrFun e (Sum.inl i))
  · apply Function.Embedding.ext
    intro i
    have h : decide (x.2 i = y.2 i) = decide (y.2 i = y.2 i) := congrFun e (Sum.inr (i,y.2 i))
    simpa using h

theorem penalty_mono {δ δ' c : ℝ} {n : ℕ} (hc : 0 ≤ c) (he : δ ≤ δ') :
    penalty n c δ ≤ penalty n c δ' :=
  add_le_add (mul_le_mul_of_nonneg_right he (by positivity)) le_rfl

namespace Bipartite

variable {W L R A J : Type} [Fintype W] [Fintype L] [Fintype R] [Fintype A]
   [Fintype J] [DecidableEq J] [Fintype Y] [Fintype I]
   (left : W → L → A) (right : W → R → A) (τ : Probe.Law W) (p : Probe.Law A)
   (h : bad (sample τ p J) (fit left right) < 1)
   (seen : W → Y) (e : I ↪ J) (P : W × (J → A) → Prop)

abbrev pairSpace (L R : Type) := (L ⊕ R) × (L ⊕ R)

def listedSuffix :=
  push (after (joint (admitted left right τ p h) (fronts left right))
      (keep (fun z => P z.1.val)))
    (Listed.ticket (recorded ∘ profile left right seen) Prod.snd e)

theorem repair_estimate [Fintype S] [DecidableEq S] (code : Y → S → Bool)
    (inj : Function.Injective code) (sub : ∀ w, P w → fit left right w)
    {c : ℝ} (hc : 0 ≤ c) :
    let D := bad (sample τ p J) P
    let E := Fintype.card (pairSpace L R)
    let B := Fintype.card S + E
    Profile.entropy (mix (sample τ p J)
      (fun z => screen (left z.1) (right z.1) (seen z.1) (pile z.2))) +
      logMarks (Fintype.card J) (Fintype.card I) ≤
      Profile.entropy (listedSuffix left right τ p h seen e P) +
        (penalty B c D + penalty (B+Fintype.card I*E) c D) := by
  let r := joint (admitted left right τ p h) (fronts left right)
  let B := recorded ∘ profile (J:=J) left right seen
  let K := fun z : W × (J → A) => screen (left z.1) (right z.1) (seen z.1) (pile z.2)
  let F := fun z : Feasible left right J × Ticket J (L ⊕ R) => P z.1.val
  have h₁ := conditioning_cost (sample τ p J) (keep (fit left right)) K (markCode code)
    (markCode_injective inj) hc
  have h₂ := conditioning_cost r (keep F)
    (fun z => atom (Listed.ticket B Prod.snd e z))
    (orderedCode (markCode code)) (orderedCode_injective (markCode_injective inj)) hc
  change Profile.entropy (push r (Listed.ticket B Prod.snd e)) ≤
    Profile.entropy (listedSuffix left right τ p h seen e P) + penalty _ c (bad r F) at h₂
  have he := (joint_listed left right τ p h seen).entropy e
  rw [Fintype.card_embedding_eq] at he
  have hh : push r B = _ := eligible_base left right τ p h seen
  have h' : bad r F ≤ bad (sample τ p J) P := by
    rw [show bad r F = _ from joint_bad (admitted left right τ p h) (fronts left right)
      (fun x => P x.val)]
    exact second_bad P h sub
  have hl := bad_mono (sample τ p J) sub
  have h₁' := h₁.trans (add_le_add le_rfl (penalty_mono hc hl))
  have h₂' := h₂.trans (add_le_add le_rfl (penalty_mono hc h'))
  change Profile.entropy (mix _ K) ≤ Profile.entropy (mix _ K) + _ at h₁'
  change Profile.entropy (push r (Listed.ticket B Prod.snd e)) =
    Profile.entropy (push r B) + logMarks _ _ at he
  rw [he,hh] at h₂'
  simp only [pairSpace,Fintype.card_sum,Fintype.card_prod] at h₁' h₂' ⊢
  unfold K at h₁'
  linarith

theorem avg_suffix
    (sub : ∀ w, P w → fit left right w)
    (hq : bad (sample τ p J) P < 1)
    (F : (Y × Set (pairSpace L R)) × Ticket I (L ⊕ R) → ℝ)
    (G : W × (J → A) → ℝ)
    (row : ∀ z : Feasible left right J, P z.val →
      avg (fronts left right z) (fun u =>
        F ((seen z.val.1,Set.range u),e.trans u)) = G z.val) :
    avg (listedSuffix left right τ p h seen e P) F =
      avg (after (sample τ p J) (keep P)) G := by
  let p₀ := admitted left right τ p h
  let P₀ := fun z : Feasible left right J => P z.val
  have hp : 0 < prob p₀ (keep P₀) := by
    have hh : bad p₀ P₀ < 1 := (second_bad P h sub).trans_lt hq
    unfold bad at hh
    linarith
  rw [listedSuffix,avg_push,joint_after p₀ (fronts left right) P₀,avg_joint,← select_twice P h sub hq,avg_push]
  apply avg_congr
  intro z hz
  have he : P z.val := by
    by_contra hn
    change 0 < (after p₀ (keep P₀)).w z at hz
    unfold after at hz
    split at hz
    · simp [keep,P₀,hn] at hz
    · rename_i hn'
      exact hn' hp
  exact row z he

end Bipartite
end Response.SATGraph
