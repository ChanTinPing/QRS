module

public import Response.ERLower.PairCompletionLoss
public import Response.ERLower.PairAlign
public import Response.ERLower.RawRepair
@[expose] public section

/-! Condition on each public word, perform actual completion and the
degree-preserving slot edit, then average on the same iid reference. -/
open Finset Real Equiv Response.ER Response.ER.Probe Response.ER.Profile
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph
variable {D V : Type} [Fintype D] [Fintype V] [DecidableEq V] [Nontrivial V]
    {m h k r s : ℕ}

def oldPairPossible (k r : ℕ) (w : PairWord V m) (P : ObservedPairs m h) :=
  if ∃ σ : V → Fin k,(oldPairConflicts w P σ).card≤r then (1:ℝ) else 0

def badAlignment (s : ℕ) (w b : PairWord V m) :=
  if s<pairLoss w b then (1:ℝ) else 0

def completeDecode (w : PairWord V m) (P : ObservedPairs m h) :=
  mix (pairCompletion P) (endpointDecoder (pairAlign w))

def pairPortfolio (q : Probe.Law D) (Q : D → Probe.Law (ObservedPairs m h))
    (w : D → PairWord V m) :=
  mix q (fun d => mix (Q d) (completeDecode (w d)))

theorem completeDecode_uniform (w : PairWord V m) :
    mix (uniform (ObservedPairs m h)) (completeDecode w)=uniform (PairWord V m) :=
  completed_endpoint_reference (pairAlign w)

theorem pairPortfolio_cost (q : Probe.Law D) (Q : D → Probe.Law (ObservedPairs m h)) (w : D → PairWord V m) :
    flatCost (pairPortfolio q Q w)≤avg q (fun d => flatCost (Q d)) :=
  portfolio_cost q Q (fun d => completeDecode (w d)) (fun d => completeDecode_uniform (w d))

theorem possible_budget_mono {a b : ℕ} (hab : a≤b) (w : PairWord V m) :
    possible k a w≤possible k b w := by
  unfold possible
  split
  · rename_i H
    obtain ⟨σ,hs⟩ := H
    rw [ite_eq_left ⟨σ,hs.trans hab⟩]
  · split <;> norm_num

theorem old_pair_to_decoded (w b : PairWord V m) (P : ObservedPairs m h) (e : PairCompletions P) :
    oldPairPossible k r w P-badAlignment s w b≤
      possible k (r+h+s) (b ∘ pairAlign w b ∘ e.val) := by
  have hA : 0≤badAlignment s w b := by unfold badAlignment; split <;> norm_num
  have hP : 0≤possible k (r+h+s) (b ∘ pairAlign w b ∘ e.val) := by unfold possible; split <;> norm_num
  by_cases hs : s<pairLoss w b
  · unfold badAlignment oldPairPossible
    rw [ite_eq_left hs]
    split <;> linarith
  · unfold badAlignment oldPairPossible
    rw [ite_eq_right hs,sub_zero]
    split
    · rename_i hv
      obtain ⟨σ,hσ⟩ := hv
      have hpaid := (completion_conflict_cost w P e σ).trans (Nat.add_le_add_right hσ h)
      have hk : possible k (r+h) (w ∘ e.val)=1 := by unfold possible; rw [ite_eq_left ⟨σ,hpaid⟩]
      have H := possible_recode (k:=k) (r:=r+h) (b ∘ pairAlign w b) w e.val (pairRename w b)
      rw [hk] at H
      exact H.trans (possible_budget_mono (by unfold pairLoss at hs; omega) _)
    · exact hP

theorem completeDecode_success (w : PairWord V m) (P : ObservedPairs m h) :
    oldPairPossible k r w P-avg (uniform (PairWord V m)) (badAlignment s w)≤
      avg (completeDecode w P) (possible k (r+h+s)) := by
  unfold completeDecode
  rw [avg_mix,pairCompletion,avg_push]
  rw [← avg_const (uniform (PairCompletions P)) (oldPairPossible k r w P-avg (uniform _) (badAlignment s w))]
  apply Probe.mono
  intro e
  rw [endpointDecoder,avg_push,← avg_const (uniform (PairWord V m)) (oldPairPossible k r w P)]
  rw [← avg_sub]
  exact Probe.mono _ (fun b => old_pair_to_decoded (k:=k) (r:=r) (s:=s) w b P e)

theorem pairPortfolio_success (q : Probe.Law D) (Q : D → Probe.Law (ObservedPairs m h)) (w : D → PairWord V m) :
    avg q (fun d => avg (Q d) (oldPairPossible k r (w d))) -
      avg q (fun d => avg (uniform (PairWord V m)) (badAlignment s (w d)))≤
      avg (pairPortfolio q Q w) (possible k (r+h+s)) := by
  unfold pairPortfolio
  simp_rw [avg_mix]
  rw [← avg_sub]
  apply Probe.mono
  intro d
  rw [← avg_const (Q d) (avg (uniform (PairWord V m)) (badAlignment s (w d))),← avg_sub]
  exact Probe.mono _ (fun G => completeDecode_success (k:=k) (r:=r) (s:=s) (w d) G)

end Response.ERLower

#print axioms Response.ERLower.pairPortfolio_cost
#print axioms Response.ERLower.pairPortfolio_success
