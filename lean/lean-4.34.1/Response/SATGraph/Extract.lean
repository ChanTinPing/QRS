module

public import Response.SATGraph.Exceptional
public import Response.SATGraph.ReadGraph
public import Response.SATGraph.SideLaw
@[expose] public section

/-!
# Reading an ordinary graph, without conditioning the public marks

The joint law projected to marks and decoded graph does not depend on
the instrument. A deficient request word may be assigned an arbitrary
ordinary graph without charging the entire entropy of those words.
-/

open scoped Classical
open Finset Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Bipartite

variable {A W X J I L B : Type} [Fintype A] [Fintype W] [Fintype X] [Fintype J]
  [Fintype I] [DecidableEq I] [Fintype L] [Fintype B] {k h : ℕ} [Nonempty (OpenGraph I h)]

def baseGraph (l r : I → A) (p : Probe.Law A) (k h : ℕ) [Nonempty (OpenGraph I h)] :=
  mix (iid p (Fin k)) fun w => push (screen l r () (pile w))
    fun z => interpret h z.2

variable (left right : W → I → A) (q : Probe.Law W) (p : Probe.Law A)
    (tag : W → X) (μ : Probe.Law J) (pin : W × J → B)

def rawOut (z : (W × J) × (Fin k → A)) :=
  screen (left z.1.1) (right z.1.1) (tag z.1.1,pin z.1) (pile z.2)

def readFull (h : ℕ) [Nonempty (OpenGraph I h)]
    (x : (X × B) × Set (pairSpace I I)) := ((x.1.1,interpret h x.2),x.1.2)

def restoreFull (x : (X × OpenGraph I h) × B) :
    (X × B) × Set (pairSpace I I) := ((x.1.1,x.2),exhibit x.1.2)

def observation (k : ℕ) :=
  mix (sample (cross q μ) p (Fin k)) (rawOut left right tag pin)

def readKernel (k h : ℕ) [Nonempty (OpenGraph I h)] :=
  conditional q tag (fun w => baseGraph (left w) (right w) p k h)

theorem projection :
    push (push (observation left right q p tag μ pin k) (readFull h)) Prod.fst =
      joint (push q tag) (readKernel left right q p tag k h) := by
  apply law_ext
  intro G
  rw [readKernel,expose,avg_push,avg_push,observation,avg_mix,sample_cross]
  simp only [baseGraph,rawOut,screen,avg_push,readFull,avg_mix,sample,avg_joint]
  apply congrArg (avg _)
  funext w
  apply congrArg (avg _)
  funext z
  exact avg_const μ (avg (uniform (Pairing.Pool flip (col (left w) (right w))
    ((deck (left w) (right w)).deal (pile z) (compatible _ _)).stock))
      (fun x => G (tag w, interpret h (visible _ _ x.val))))

theorem rescue [DecidableEq L] (code : X × B → L → Bool) (inj : Function.Injective code)
    (hk : Fintype.card I = k+h) {c : ℝ} (hc : 0 ≤ c) :
    Profile.entropy (observation left right q p tag μ pin k) ≤
      Profile.entropy (joint (push q tag) (readKernel left right q p tag k h)) +
        log (Fintype.card B) + penalty (Fintype.card (L ⊕ pairSpace I I)) c
          (bad (sample q p (Fin k)) (fit left right)) := by
  have good (w : (W × J) × (Fin k → A)) (hw : augment (fit left right) w) :
      ∀ x, 0 < (rawOut left right tag pin w).w x →
       restoreFull (readFull h x) = x := by
    intro x hx
    obtain ⟨P,_,rfl⟩ := push_support hx
    exact Prod.ext rfl (fitted (left w.1.1) (right w.1.1) P.val w.2 P.property
      hw (by simpa only [Fintype.card_fin] using hk))
  have he := rare_code (sample (cross q μ) p (Fin k)) (rawOut left right tag pin)
    (augment (fit left right)) (readFull h) restoreFull good (markCode code)
    (markCode_injective inj) hc
  rw [augment_bad] at he
  have hr := forget_tag (push (observation left right q p tag μ pin k)
    (readFull h)) Prod.fst Prod.snd (fun _ _ _ _ => Prod.ext)
  rw [projection] at hr
  exact he.trans (add_le_add hr le_rfl)

end Response.SATGraph.Bipartite
