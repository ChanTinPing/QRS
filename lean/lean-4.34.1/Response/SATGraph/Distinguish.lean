module

public import Response.SATGraph.Shannon
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-!
# Cost of distinguishing edges in an exchangeable order

An independent record, or a dependent one such as colours disclosed by
pins, may already be public. What matters is invariance of the *joint*
law under order changes and observability of the underlying unordered set.
-/

open scoped Classical
open Real Finset Equiv Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {J I X W Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype W] [Fintype Y]

structure Listed (q : Probe.Law W) (base : W → Y) (ord : W → J ↪ X) : Prop where
  covers : ∀ v w, 0 < q.w v → 0 < q.w w → base v = base w →
    ∀ j, ∃ i, ord v i = ord w j
  swap : ∀ g : Perm J, ∀ F : Y → (J ↪ X) → ℝ,
    avg q (fun w => F (base w) (g.toEmbedding.trans (ord w))) =
    avg q (fun w => F (base w) (ord w))

namespace Listed
variable {q : Probe.Law W} {base : W → Y} {ord : W → J ↪ X}
    (h : Listed q base ord) (e : I ↪ J)

def ticket (base : W → Y) (ord : W → J ↪ X) (e : I ↪ J) (w : W) :=
  (base w,e.trans (ord w))

include h

omit [Fintype J] in
theorem equal_law (e' : I ↪ J) :
    push q (ticket base ord e') = push q (ticket base ord e) := by
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair e e' e.injective e'.injective
  apply law_ext
  intro F
  rw [avg_push,avg_push]
  refine Eq.trans ?_ (h.swap g (fun y z => F (y,e.trans z)))
  apply congrArg (avg q)
  funext w
  unfold ticket
  congr 2
  exact Function.Embedding.ext (fun i => congrArg (ord w) (hg i).symm)

omit [Fintype I] [Fintype J] [Fintype X] [Fintype Y] in
theorem unique_ticket {v w : W} (hv : 0 < q.w v) (hw : 0 < q.w w)
    (hb : base v = base w) :
    ∃! i : I ↪ J, ticket base ord i v = ticket base ord e w := by
  choose u hu using h.covers v w hv hw hb
  have hf : Function.Injective u := by
    intro i j e'
    apply (ord w).injective
    rw [← hu,← hu,e']
  let i : I ↪ J := e.trans ⟨u,hf⟩
  refine ⟨i,Prod.ext hb (Function.Embedding.ext (fun r => hu (e r))),?_⟩
  intro j hj
  have hc : j.trans (ord v) = e.trans (ord w) := congrArg Prod.snd hj
  apply Function.Embedding.ext
  intro a
  apply (ord v).injective
  exact (DFunLike.congr_fun hc a).trans (hu (e a)).symm

theorem probability {w : W} (hw : 0 < q.w w) :
    (Fintype.card (I ↪ J):ℝ) * (push q (ticket base ord e)).w (ticket base ord e w) =
      (push q base).w (base w) := by
  let s := ticket base ord e w
  have ha : (∑ i : I ↪ J, (push q (ticket base ord i)).w s) =
      (push q base).w (base w) := by
    simp only [push,mix]
    rw [← Probe.avg_sum]
    apply avg_congr
    intro v hv
    by_cases he : base v = base w
    · obtain ⟨i,hi,hu⟩ := h.unique_ticket e hv hw he
      rw [sum_eq_single i]
      · simp [atom,s,hi,he]
      · intro j _ hn
        exact ite_eq_right (fun eq => hn (hu j eq))
      · simp
    · have he' (i : I ↪ J) : ticket base ord i v ≠ s := fun eq => he (congrArg Prod.fst eq)
      simp [atom,he',he]
  simp only [fun i => h.equal_law e i,sum_const,card_univ,nsmul_eq_mul] at ha
  exact ha

theorem entropy :
    Profile.entropy (push q (ticket base ord e)) =
      Profile.entropy (push q base) + Real.log (Fintype.card (I ↪ J)) := by
  rw [entropy_own,entropy_own,avg_push,avg_push]
  have : Nonempty (I ↪ J) := ⟨e⟩
  have hcard : (0:ℝ) < Fintype.card (I ↪ J) := by positivity
  rw [← avg_const q (Real.log _),← Probe.add]
  apply avg_congr
  intro w hw
  have hp : 0 < (push q (ticket base ord e)).w (ticket base ord e w) :=
    mix_pos hw (by simp [atom])
  rw [← h.probability e hw,Real.log_mul hcard.ne' hp.ne']
  ring

end Listed
end Response.SATGraph
