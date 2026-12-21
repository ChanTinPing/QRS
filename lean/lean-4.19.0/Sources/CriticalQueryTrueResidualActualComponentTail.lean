module

public import CriticalQueryTrueResidualComponentTail
public import CriticalQueryTrueResidualCanonicalRoom
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Reference
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def trueComponentKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₀ : CanonicalCursor V) (h : List (Arrival (V:=V))) : FiniteLaw (Arrival (V:=V)) :=
  let T := canonicalHistory G T₀ h
  if T.state.queue.current≠[] then
    arrivalLaw G (canonicalArrival T) else arrivalPointLaw none

theorem component_pathLaw_congr_horizon {A : Type*} [Fintype A]
    (K J : List A→FiniteLaw A) (n : ℕ) (h : List A)
    (hK : ∀ hs,hs.length<h.length+n→K hs=J hs) :
    pathLaw K h n=pathLaw J h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [pathLaw,pathLaw,hK h (by omega)]
    congr 1
    funext x
    apply ih
    intro hs hL
    apply hK
    simp only [List.length_cons] at hL
    omega

theorem trueComponent_guarded_eq_ordinary
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (n Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hRoom : n*Δ<T₀.state.unseen.card) (p : ℝ)
    (hRate : (T₀.quota:ℝ)/(T₀.state.unseen.card-n*Δ:ℕ)≤p) :
    pathLaw (trueComponentGuardedKernel G p T₀) [] n =
      pathLaw (trueComponentKernel G T₀) [] n := by
  apply component_pathLaw_congr_horizon
  intro h hh
  have hR := (canonicalHistory_rate_le G T₀ h n Δ hOne hΔ hRoom (by simp at hh; omega)).trans hRate
  unfold trueComponentGuardedKernel trueComponentKernel
  dsimp only
  simp only [hR,and_true]

/-- Rooted component tail in the actual fixed-size lazy FIFO itself.
The artificial rate cap has been removed deterministically on the
specified finite horizon. Accepting every one of n pops is the
event that the rooted component contains at least n vertices. -/
theorem true_component_exact_slice_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x)
    (n Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hRoom : n*Δ<T₀.state.unseen.card)
    (hRate : (T₀.quota:ℝ)/(T₀.state.unseen.card-n*Δ:ℕ)≤p) :
    eventProb (pathLaw (trueComponentKernel G T₀) [] n)
      (allAlive (fun o : Arrival (V:=V)=>o≠none) n)≤
        siteQueuePotential φ δ T₀*Real.exp (-(δ^2/256*(n:ℝ))) := by
  rw [←trueComponent_guarded_eq_ordinary G T₀ n Δ hOne hΔ hRoom p hRate]
  exact true_component_guarded_tail G T₀ p δ hp hδ φ hφ hRow n

theorem true_component_single_root_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (v : V) (hQ : active T₀.state.queue=[v])
    (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x)
    (n Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hRoom : n*Δ<T₀.state.unseen.card)
    (hRate : (T₀.quota:ℝ)/(T₀.state.unseen.card-n*Δ:ℕ)≤p) :
    eventProb (pathLaw (trueComponentKernel G T₀) [] n)
      (allAlive (fun o : Arrival (V:=V)=>o≠none) n)≤
        (1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ))) := by
  apply (true_component_exact_slice_tail G T₀ p δ hp hδ φ hφ hRow n Δ hOne hΔ hRoom hRate).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  simp only [siteQueuePotential,hQ,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have H := mul_le_mul_of_nonneg_left (hφ v).2 hδ
  linarith only [H]

end
end JSP960.CriticalQuery.FixedSample
