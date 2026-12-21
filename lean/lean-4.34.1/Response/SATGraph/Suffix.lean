module

public import Response.SATGraph.Fitted
@[expose] public section

/-!
# A prefix test leaves the suffix fresh

Pushforward commutes with selection by a test of the output. This
includes a test of probability zero, with the prior as the fallback.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W Y A : Type} [Fintype W] [Fintype Y] [Fintype A]

theorem select_push {q : Probe.Law W} (f : W → Y) (G : Y → Prop) :
    push (after q (keep (fun w => G (f w)))) f = after (push q f) (keep G) := by
  have he : prob (push q f) (keep G) = prob q (keep (fun w => G (f w))) := avg_push _ _ _
  apply law_ext
  intro F
  rw [avg_push]
  by_cases h : 0 < prob (push q f) (keep G)
  · apply mul_left_cancel₀ h.ne'
    conv_lhs => rw [he,bayes]
    rw [bayes,avg_push]
    rfl
  · have hh := h
    rw [he] at hh
    unfold after
    split
    · rename_i he'; exact False.elim (hh he')
    exact (avg_push _ _ _).symm

namespace Bipartite

variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
  (τ : Probe.Law W) (p : Probe.Law A)

def suffix (z : (W × (J → A)) × (I → A)) : W × (J ⊕ I → A) :=
  (z.1.1, Sum.elim z.1.2 z.2)

def prefixOf (P : W × (J → A) → Prop) (z : W × (J ⊕ I → A)) : Prop :=
  P (z.1,z.2 ∘ Sum.inl)

theorem raw_suffix :
    push (joint (sample τ p J) (fun _ => iid p I)) suffix = sample τ p (J ⊕ I) := by
  apply law_ext
  intro G
  simp only [avg_push,sample,avg_joint,suffix]
  apply congrArg (avg τ)
  funext w
  exact (iid_split p (fun u => G (w,u))).symm

theorem prefix_bad (P : W × (J → A) → Prop) :
    bad (sample τ p (J ⊕ I)) (prefixOf P) = bad (sample τ p J) P := by
  rw [← raw_suffix τ p,bad_image]
  exact joint_bad _ _ P

theorem suffix_after (P : W × (J → A) → Prop) :
    after (sample τ p (J ⊕ I)) (keep (prefixOf P)) =
    push (joint (after (sample τ p J) (keep P)) (fun _ => iid p I)) suffix := by
  rw [← raw_suffix τ p,← select_push,← joint_after]
  rfl

end Bipartite
end Response.SATGraph
