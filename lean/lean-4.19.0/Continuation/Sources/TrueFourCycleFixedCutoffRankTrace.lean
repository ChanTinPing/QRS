module

public import TrueFourCycleTimedClockScale
public import BookJointSurvivalPhysicalRawCap
public import PriorityClockLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

def lastCutoffClock {m : ℕ} (x : Fin m→ℝ) (t : ℝ) : Fin (m+1)→ℝ :=
  Fin.lastCases t x

theorem last_cutoff_clock_strict {m : ℕ} (x : Fin m→ℝ) (t : ℝ)
    (hs : StrictMono x) (hCut : ∀ i,x i<t) :
    StrictMono (lastCutoffClock x t) := by
  intro i j
  refine Fin.lastCases ?_ (fun j=>?_) j
  · refine Fin.lastCases ?_ (fun i=>?_) i
    · intro h
      exact (lt_irrefl _ h).elim
    · intro _
      simpa [lastCutoffClock] using hCut i
  · refine Fin.lastCases ?_ (fun i=>?_) i
    · intro h
      exact (not_lt_of_ge (Fin.le_last _) h).elim
    · intro h
      simpa [lastCutoffClock] using hs (Fin.castSucc_lt_castSucc_iff.mp h)

/-- Exact action-list equality on each full rank chamber at cutoff 2.
Use any selector on the physical type indices, including selectors that
read padded replicas. No assumptions about conditional clock magnitudes. -/
theorem fixed_cutoff_two_timed_rank_trace
    {O C I : Type*} {m : ℕ} (e : Fin m≃I)
    (x : I→ℝ) (hs : x∈PriorityClockLaw.chamber e) (h₁ : ∀ i,x i≤1)
    (key : O→I) (cat : C→List O) (next : O→C) (k : ℕ) (c : C) :
    timed (x ∘ key) cat next k c (2:ℝ) =
      timed (fun o=>(e.symm (key o)).castSucc) cat next k c (Fin.last m) := by
  have hs' : StrictMono (x ∘ e) := hs
  let E : Fin (m+1)↪o ℝ := OrderEmbedding.ofStrictMono (lastCutoffClock (x ∘ e) 2)
    (last_cutoff_clock_strict _ _ hs' (fun i=>(h₁ (e i)).trans_lt (by norm_num)))
  have hh := timed_clock_embedding E (fun o=>(e.symm (key o)).castSucc) cat next k c (Fin.last m)
  have hGetter : (E ∘ fun o=>(e.symm (key o)).castSucc)=x ∘ key := by
    funext o
    simp [E,lastCutoffClock,Function.comp_def]
  have hLast : E (Fin.last m)=2 := by simp [E,lastCutoffClock]
  simpa only [hGetter,hLast] using hh

/-- A physically supported raw-depth violation depends on the chosen
coordinate ranking only; arbitrary default clock values outside the
offered roster cannot affect the predicate. -/
theorem raw_offer_walk_congr_rank {V W : Type*} [LinearOrder V] [LinearOrder W]
    (offers : Finset Offer) (x : Offer→V) (y : Offer→W) (k : ℕ)
    (hRank : ∀ a∈offers,∀ b∈offers,x a<x b ↔ y a<y b) :
    rawOfferWalkWithin offers x k ↔ rawOfferWalkWithin offers y k := by
  constructor
  · rintro ⟨l,hLen,hMem,hChain,hOrder⟩
    refine ⟨l,hLen,hMem,hChain,List.Pairwise.imp_of_mem ?_ hOrder⟩
    intro a b ha hb hab
    exact (hRank b (hMem b hb) a (hMem a ha)).mp hab
  · rintro ⟨l,hLen,hMem,hChain,hOrder⟩
    refine ⟨l,hLen,hMem,hChain,List.Pairwise.imp_of_mem ?_ hOrder⟩
    intro a b ha hb hab
    exact (hRank b (hMem b hb) a (hMem a ha)).mpr hab

end
end JSP960.TrueFourCycle
