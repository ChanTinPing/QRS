module

public import SATEnergyActualHistory
@[expose] public section

/-!
# Surviving typed SAT words really make a legal hard cover

A right word is locally conflict-free and sends a false warning whenever
one of its same-variable opposite-sign ports is hit. A left word sends the
hit demanded by two incoming false warnings. The physical matching
identifies the warning/hit records; only filled positions are required to
agree. Discarding all hits from holes cannot hurt these one-way
constraints on an entirely visible clause. Hence the hard-defect cost is
at most the number of touched clauses, without a multiplier by degree.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.SATGraph

variable {n m h : ℕ}

def survivingHits (P : OpenGraph (Ports m) h) (leftHit : Fin m → Fin 3 → Bool) :
    Fin m → Fin 3 → Bool :=
  fun i j => if (i,j) ∈ P.1.val then false else leftHit i j

theorem survivingHits_of_true (P : OpenGraph (Ports m) h) (leftHit : Fin m → Fin 3 → Bool)
    {i : Fin m} {j : Fin 3} (he : survivingHits P leftHit i j = true) :
    (i,j) ∉ P.1.val ∧ leftHit i j = true := by
  by_cases hi : (i,j) ∈ P.1.val
  · simp [survivingHits,hi] at he
  · simpa [survivingHits,hi] using he

def wordHardCover (v : Inventory n m) (P : OpenGraph (Ports m) h)
    (e : Completions P) (leftHit : Fin m → Fin 3 → Bool) : HardCover (assemble v e.val) :=
  hardFromHits (assemble v e.val) (survivingHits P leftHit)

/-- Messages of one finite word table, compared at each actual filled edge.
Right words may use all their sockets to certify absence of conflict; no
assumption is made about the graph law conditional on seeing those words. -/
structure WordHardChecks (v : Inventory n m) (P : OpenGraph (Ports m) h)
    (e : Completions P) (leftHit leftWarn : Fin m → Fin 3 → Bool)
    (rightHit rightWarn : Ports m → Bool) : Prop where
  matchHit : ∀ i j, (i,j) ∉ P.1.val → leftHit i j = rightHit (e.val (i,j))
  matchWarn : ∀ i j, (i,j) ∉ P.1.val → leftWarn i j = rightWarn (e.val (i,j))
  rightLegal : ∀ (p q : Ports m), (v p).1 = (v q).1 →
    (v p).2 ≠ (v q).2 → rightHit p = true → rightHit q = true → False
  rightSends : ∀ (p q : Ports m), (v p).1 = (v q).1 → (v q).2 = !(v p).2 →
    rightHit q = true → rightWarn p = true
  leftSends : ∀ i j, (∀ k, k ≠ j → leftWarn i k = true) → leftHit i j = true

theorem visible_wordHardCover {v : Inventory n m} {P : OpenGraph (Ports m) h}
    {e : Completions P} {leftHit leftWarn : Fin m → Fin 3 → Bool} {rightHit rightWarn : Ports m → Bool}
    (checks : WordHardChecks v P e leftHit leftWarn rightHit rightWarn)
    (i : Fin m) (hi : ∀ j, (i,j) ∉ P.1.val) :
    (wordHardCover v P e leftHit).Good i := by
  let F := assemble v e.val
  let activeHit := survivingHits P leftHit
  have hport (x : Fin n) (b : Bool) (hsee : sees F activeHit x b) :
      ∃ p, (v p).1 = x ∧ (v p).2 = b ∧ rightHit p = true := by
    obtain ⟨u,j,hu,hj,hHit⟩ := hsee
    obtain ⟨ha,hh⟩ := survivingHits_of_true P leftHit hHit
    exact ⟨e.val (u,j),hu,hj,(checks.matchHit u j ha).symm.trans hh⟩
  apply hardFromHits_good F activeHit i
  · intro j _ hbad
    obtain ⟨p,hp,hpSign,hpHit⟩ := hport _ _ hbad.1
    obtain ⟨q,hq,hqSign,hqHit⟩ := hport _ _ hbad.2
    exact checks.rightLegal p q (hp.trans hq.symm) (by rw [hpSign,hqSign]; decide) hpHit hqHit
  · intro j hj
    have hleft : leftHit i j = true := by
      apply checks.leftSends
      intro k hkj
      obtain ⟨p,hp,hpSign,hpHit⟩ := hport _ _ (hj k hkj)
      exact (checks.matchWarn i k (hi k)).trans
        (checks.rightSends (e.val (i,k)) p hp.symm hpSign hpHit)
    simpa [activeHit,survivingHits,hi j] using hleft

/-- A genuine deterministic repaired assignment from the compatible words
of one hidden finite matching. It is charged for at most h touched clauses,
for repeated-name clauses, and for all actual coincident soft clocks. -/
theorem openOpt_le_word_repair {v : Inventory n m} {P : OpenGraph (Ports m) h}
    {e : Completions P} {leftHit leftWarn : Fin m → Fin 3 → Bool} {rightHit rightWarn : Ports m → Bool}
    (checks : WordHardChecks v P e leftHit leftWarn rightHit rightWarn)
    (L : ℕ) (self : Fin n → BinaryRequests) (tie : Fin n → ℕ → Bool) (fallback : Assignment n)
    (hself : ∀ x r b, L ≤ r → ¬ self x r b) :
    openOpt v P ≤ h +
      (Finset.univ.filter (fun i : Fin m =>
        ¬ Function.Injective (fun j => (assemble v e.val i j).1))).card +
      ∑ i : Fin m, (tiePairs ((wordHardCover v P e leftHit).Soft i)
        (cavityClocks L (clauseCavity (assemble v e.val) self
          (clockHistory (wordHardCover v P e leftHit) self tie fallback L) i))).card := by
  let badHole := P.1.val.image Prod.fst
  let badRepeat := Finset.univ.filter (fun i : Fin m =>
    ¬ Function.Injective (fun j => (assemble v e.val i j).1))
  have hgood (i : Fin m) (hb : i ∉ badHole ∪ badRepeat) :
      (wordHardCover v P e leftHit).Good i := by
    apply visible_wordHardCover checks
    intro j hj
    exact hb (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,j),hj,rfl⟩))
  have hdist (i : Fin m) (hb : i ∉ badHole ∪ badRepeat) :
      Function.Injective (fun j => (assemble v e.val i j).1) := by
    by_contra he
    exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  have hcard : badHole.card ≤ h := Finset.card_image_le.trans_eq P.1.property
  have hbad : (badHole ∪ badRepeat).card ≤ h + badRepeat.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right hcard _)
  exact (openOpt_le_actualHistory v P e (wordHardCover v P e leftHit)
    L self tie fallback (badHole ∪ badRepeat) hgood hdist hself).trans (Nat.add_le_add_right hbad _)

#print axioms survivingHits_of_true
#print axioms visible_wordHardCover
#print axioms openOpt_le_word_repair
end Response.SATModel.EnergyBridge
