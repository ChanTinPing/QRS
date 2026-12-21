module

public import Response.SATGraph.Rewire
@[expose] public section

/-!
# The repair experiment, disintegrated at the common old graph

The density loss below is for the prefix event alone. No concentration of
an extended order conditional on a fitted graph is used. The random word,
the graph selected on it and the independent request suffix are precisely
the three successive averages on the right-hand side of `repair_view`.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite
open Pairing

variable {W L R A J I Y : Type} [Fintype W] [Fintype L] [Fintype R] [Fintype A]
    [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I] [Fintype Y]
    (left : W → L → A) (right : W → R → A) (τ : Probe.Law W) (p : Probe.Law A)
    (P : W × (J → A) → Prop)
    (sub : ∀ z, P z → usable (left z.1) (right z.1) z.2 (Fintype.card I))
    (hq : bad (sample τ p J) P < 1)
    (seen : W → Y)

include sub
omit [DecidableEq J] [DecidableEq I] [Fintype W] [Fintype A] in
theorem prefix_fit (z : W × (J ⊕ I → A)) (hz : prefixOf P z) : fit left right z := by
  obtain ⟨w,t⟩ := z
  have he : t = Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) := by
    ext j; cases j <;> rfl
  rw [he]
  exact (fits _ _ _).mp (usable_full _ _ _ (t ∘ Sum.inr) (sub (w,t ∘ Sum.inl) hz))

include hq

theorem can_draw :
    bad (sample τ p (J ⊕ I)) (fit left right) < 1 := by
  refine (bad_mono _ (prefix_fit left right P sub)).trans_lt ?_
  rwa [prefix_bad]

def repaired :=
  listedSuffix left right τ p (can_draw left right τ p P sub hq)
    seen (rear J I) (prefixOf P)

omit hq [Fintype W] [Fintype Y] [DecidableEq J] [DecidableEq I] in
theorem read_suffix (F : (Y × Set (pairSpace L R)) × Ticket I (L ⊕ R) → ℝ)
    (z : Feasible left right (J ⊕ I)) (hz : prefixOf P z.val) :
    avg (fronts left right z) (fun u =>
      F ((seen z.val.1,Set.range u),(rear J I).trans u)) =
    avg (uniform (Pool flip (col (left z.val.1) (right z.val.1))
      ((deck (left z.val.1) (right z.val.1)).deal (pile (z.val.2 ∘ Sum.inl))
        (compatible _ _)).stock)) (fun T =>
      pending (left z.val.1) (right z.val.1) (z.val.2 ∘ Sum.inr) T.val
        (fun a b => F ((seen z.val.1,a),b))) := by
  obtain ⟨⟨w,t⟩,hf⟩ := z
  obtain ⟨⟨u,v⟩,rfl⟩ := (juxtapose J I A).surjective t
  let : Nonempty ((blank flip (col (left w) (right w))).Order (request (Sum.elim u v))) :=
    (fits _ _ _).mpr hf
  rw [fronts,avg_push]
  exact repair_average (left w) (right w) u v (sub (w,u) hz)
    (fun a b => F ((seen w,a),b))

theorem repair_view (F : (Y × Set (pairSpace L R)) × Ticket I (L ⊕ R) → ℝ) :
    avg (repaired left right τ p P sub hq seen) F =
      avg (after (sample τ p J) (keep P)) (fun z =>
        avg (uniform (Pool flip (col (left z.1) (right z.1))
          ((deck (left z.1) (right z.1)).deal (pile z.2) (compatible _ _)).stock))
          (fun T => avg (iid p I) (fun v =>
            pending (left z.1) (right z.1) v T.val (fun a b => F ((seen z.1,a),b))))) := by
  let G := fun z : W × (J ⊕ I → A) =>
    avg (uniform (Pool flip (col (left z.1) (right z.1))
      ((deck (left z.1) (right z.1)).deal (pile (z.2 ∘ Sum.inl)) (compatible _ _)).stock))
      (fun T => pending (left z.1) (right z.1) (z.2 ∘ Sum.inr) T.val
        (fun a b => F ((seen z.1,a),b)))
  have ht := avg_suffix left right τ p (can_draw left right τ p P sub hq) seen
    (rear J I) (prefixOf P) (prefix_fit left right P sub)
    (by rwa [prefix_bad]) F G (read_suffix left right P sub seen F)
  rw [suffix_after,avg_push,avg_joint] at ht
  refine ht.trans ?_
  apply congrArg (avg _)
  funext z
  exact Probe.swap (iid p I) (uniform (Pool flip (col (left z.1) (right z.1))
      ((deck (left z.1) (right z.1)).deal (pile z.2) (compatible _ _)).stock)) (fun v T =>
    pending (left z.1) (right z.1) v T.val (fun a b => F ((seen z.1,a),b)))

section Finite

variable {m b : ℕ}
    (E : W × (Fin m → A) → Prop)
    (good : ∀ z, E z → usable (left z.1) (right z.1) z.2 b)
    (positive : bad (sample τ p (Fin m)) E < 1)

omit sub hq in
theorem paid_repair {S : Type} [Fintype S] [DecidableEq S]
    (code : Y → S → Bool) (inj : Function.Injective code)
    {c : ℝ} (hc : 0 ≤ c) :
    let D := bad (sample τ p (Fin m)) E
    let e := Fintype.card (pairSpace L R)
    let n := Fintype.card S + e
    Profile.entropy (target τ p (m+b)
      (fun w v => screen (left w) (right w) (seen w) v)) + logMarks (m+b) b ≤
      Profile.entropy (repaired (I:=Fin b) left right τ p E
        (by simpa only [Fintype.card_fin] using good) positive seen) +
        (penalty n c D + penalty (n+b*e) c D) := by
  have hs : ∀ z, E z → usable (left z.1) (right z.1) z.2 (Fintype.card (Fin b)) := by
    simpa only [Fintype.card_fin] using good
  have ht := repair_estimate left right τ p (can_draw left right τ p E hs positive)
    seen (rear (Fin m) (Fin b)) (prefixOf E) code inj
    (prefix_fit left right E hs) hc
  rw [target_orders]
  simp only [prefix_bad,Fintype.card_sum,Fintype.card_fin] at ht
  exact ht

end Finite

end Response.SATGraph.Bipartite
