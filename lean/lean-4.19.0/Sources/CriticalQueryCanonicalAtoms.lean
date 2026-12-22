module

public import CriticalQueryCanonicalScheduler
@[expose] public section

/-!
# Exact one-step observation atoms of the concrete FIFO scheduler
The pop atom is a hypergeometric fiber probability and the forced-root
atom is uniform in the currently unseen population.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem arrival_mass_observable (p : FiniteLaw (Arrival (V:=V))) (v : Arrival (V:=V)) :
    p.mass v=pathMean p (fun w=>if w=v then 1 else 0) := by
  unfold pathMean
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  have hf : (univ : Finset (Arrival (V:=V))).filter (fun w=>w=v)={v} := by ext w; simp
  rw [hf,sum_singleton]

theorem canonical_pop_mass (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (U H : Finset V) (k : ℕ) (hk : k≤U.card) (hHB : H⊆hostHits G x U)
    (hH : H.card≤k) (hR : k-H.card≤(U \ hostHits G x U).card) :
    (arrivalLaw G (.pop x U k hk)).mass (some (.inl H)) =
      ((U \ hostHits G x U).powersetCard (k-H.card)).card/(U.powersetCard k).card := by
  rw [arrival_mass_observable]
  simp only [arrivalLaw,pathMean_mapLaw,trueReadSubset,pathMean_sliceLaw,Function.comp_def,
    Option.some.injEq,Sum.inl.injEq]
  have hh := sliceMean_batch U (hostHits G x U) H k (filter_subset _ _) hHB hH hk hR
    (fun _=>1)
  simpa only [sliceMean_one _ _ hR,mul_one] using hh

theorem canonical_root_mass (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (U : Finset V) (hU : U.Nonempty) (hx : x∈U) :
    (arrivalLaw G (.root U hU)).mass (some (.inr x)) = 1/(U.card:ℝ) := by
  rw [arrival_mass_observable]
  simp only [arrivalLaw,pathMean_mapLaw,Function.comp_def,Option.some.injEq,Sum.inr.injEq]
  unfold pathMean
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  have hh : (univ : Finset V).filter (fun w=>w=x)={x} := by ext w; simp
  rw [hh,sum_singleton]
  exact ite_eq_left hx

def modeConsistent (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) :
    Observation V→Prop
  | .batch B _ => ∃ x rest,T.state.queue.current=x::rest ∧ B=hostHits G x T.state.unseen
  | .restart _ => T.state.queue.current=[]

def canonicalTrace (G : SimpleGraph V) [DecidableRel G.Adj] :
    CanonicalCursor V→List (Observation V)→Prop
  | _,[] => True
  | T,y::ys => modeConsistent G T y ∧ canonicalTrace G (canonicalAdvance G T (fifoArrival y)) ys

noncomputable def scheduledAtom (G : SimpleGraph V) [DecidableRel G.Adj] (f : Finset V→ℝ) :
    CanonicalCursor V→List (Observation V)→ℝ
  | T,[] => sliceMean T.state.unseen T.quota f
  | T,y::ys =>
    (arrivalLaw G (canonicalArrival T)).mass (fifoArrival y) *
      scheduledAtom G f (canonicalAdvance G T (fifoArrival y)) ys

theorem canonical_transcript_atom (G : SimpleGraph V) [DecidableRel G.Adj] (f : Finset V→ℝ)
    (T : CanonicalCursor V) (ys : List (Observation V))
    (h1 : canonicalTrace G T ys) (h2 : feasible T.state.unseen T.quota ys) :
    scheduledAtom G f T ys=lazyWeight f T.state.unseen T.quota ys := by
  induction ys generalizing T with
  | nil => simp [scheduledAtom,lazyWeight]
  | cons y ys ih =>
    have hm := h1.1
    have hn := h1.2
    cases y with
    | batch B H =>
      obtain ⟨x,rest,hQ,rfl⟩ := hm
      simp only [feasible] at h2
      obtain ⟨hBU,hHB,hC,hU,hR,hF⟩ := h2
      have he : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
          T.quota-H.card≤(T.state.unseen \ hostHits G x T.state.unseen).card := ⟨hHB,hC,hR⟩
      simp only [scheduledAtom,canonicalArrival,canonicalAdvance,hQ,fifoArrival,dite_eq_left he,lazyWeight]
      rw [canonical_pop_mass G x T.state.unseen H T.quota T.valid hHB hC hR]
      apply congrArg (fun y : ℝ => (((T.state.unseen \ hostHits G x T.state.unseen).powersetCard
        (T.quota-H.card)).card:ℝ)/(T.state.unseen.powersetCard T.quota).card*y)
      have hh := ih (canonicalAdvance G T (fifoArrival (.batch (hostHits G x T.state.unseen) H))) hn
      simp only [fifoArrival,canonicalAdvance,hQ,dite_eq_left he,actualPop] at hh
      exact hh hF
    | restart x =>
      have hQ : T.state.queue.current=[] := hm
      have hP : 0<T.quota := by
        cases hq : T.quota with
        | zero => simp [feasible,hq] at h2
        | succ k => omega
      let k := T.quota-1
      have hq : T.quota=k+1 := by dsimp [k]; omega
      have hF : x∈T.state.unseen ∧ k≤(T.state.unseen.erase x).card ∧
          feasible (T.state.unseen.erase x) k ys := by
        simpa only [hq,feasible] using h2
      have hU : T.state.unseen.Nonempty := ⟨x,hF.1⟩
      have hOn : T.state.unseen.Nonempty ∧ 0<T.quota := ⟨hU,hP⟩
      have he : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card :=
        ⟨hF.1,hP,hF.2.1⟩
      simp only [scheduledAtom,canonicalArrival,canonicalAdvance,hQ,fifoArrival,dite_eq_left hOn,dite_eq_left he]
      rw [canonical_root_mass G x _ hU hF.1]
      have hR : lazyWeight f T.state.unseen T.quota (.restart x::ys) =
          (1/(T.state.unseen.card:ℝ))*lazyWeight f (T.state.unseen.erase x) k ys := by
        conv_lhs => arg 3; rw [hq]
        rfl
      rw [hR]
      apply congrArg (fun y : ℝ => (1/(T.state.unseen.card:ℝ))*y)
      have hh := ih (canonicalAdvance G T (fifoArrival (.restart x))) hn
      simp only [fifoArrival,canonicalAdvance,hQ,dite_eq_left he,actualRestart] at hh
      exact hh hF.2.2

/-- Exact eager original-sample / canonical conditional-kernel law.
This applies to every observable on the final residual retained set. -/
theorem canonical_matches_eager (G : SimpleGraph V) [DecidableRel G.Adj] (f : Finset V→ℝ)
    (T : CanonicalCursor V) (ys : List (Observation V))
    (h1 : canonicalTrace G T ys) (h2 : feasible T.state.unseen T.quota ys) :
    scheduledAtom G f T ys=sliceMean T.state.unseen T.quota (eagerWeight f ys) :=
  (canonical_transcript_atom G f T ys h1 h2).trans (eager_eq_lazy f T.state.unseen T.quota ys h2).symm

#print axioms canonical_matches_eager
end
end JSP960.CriticalQuery.FixedSample
