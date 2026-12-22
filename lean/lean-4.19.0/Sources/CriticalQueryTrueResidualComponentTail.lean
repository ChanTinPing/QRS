module

public import CriticalQueryTrueResidualCanonicalPotential
public import CriticalQueryTrueResidualKilledPotential
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Reference
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def trueComponentGuardedKernel (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (T₀ : CanonicalCursor V) (h : List (Arrival (V:=V))) : FiniteLaw (Arrival (V:=V)) :=
  let T := canonicalHistory G T₀ h
  if T.state.queue.current≠[] ∧ (T.quota:ℝ)/T.state.unseen.card≤p then
    arrivalLaw G (canonicalArrival T) else arrivalPointLaw none

omit [DecidableEq V] [Fintype V] in
theorem siteQueuePotential_lower (φ : V→ℝ) (δ : ℝ) (hδ : 0≤δ)
    (hφ : ∀ x,1/2≤φ x∧φ x≤2) (T : CanonicalCursor V) :
    1≤siteQueuePotential φ δ T := by
  unfold siteQueuePotential
  have H (l : List V) : 1≤(l.map (fun x=>1+δ*φ x/16)).prod := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.map_cons,List.prod_cons]
      have h : 0≤δ*φ z/16 := by have := (hφ z).1; positivity
      exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right h) ih
  exact H _

/-- Component tail under the actual fixed-size conditional offspring
oracle, killing on empty queue or if the conservative retention bound
fails. To remove the latter, check the deterministic unseen-pool
inequality on the chosen finite horizon. -/
theorem true_component_guarded_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x)
    (n : ℕ) :
    eventProb (pathLaw (trueComponentGuardedKernel G p T₀) [] n)
      (allAlive (fun o : Arrival (V:=V)=>o≠none) n)≤
        siteQueuePotential φ δ T₀*Real.exp (-(δ^2/256*(n:ℝ))) := by
  classical
  let K := trueComponentGuardedKernel G p T₀
  let W := fun h=>siteQueuePotential φ δ (canonicalHistory G T₀ h)
  have hLow (h) : 1≤W h := siteQueuePotential_lower φ δ hδ hφ _
  have hStep (h) : Real.exp (δ^2/256)*pathMean (K h) (fun o=>if o≠none then W (o::h) else 0)≤W h := by
    let T := canonicalHistory G T₀ h
    by_cases hg : T.state.queue.current≠[] ∧ (T.quota:ℝ)/T.state.unseen.card≤p
    · have hk : K h=arrivalLaw G (canonicalArrival T) := ite_eq_left hg
      rw [hk]
      obtain ⟨x,L,hQ⟩ := List.exists_cons_of_ne_nil hg.1
      apply le_trans _ (canonical_site_potential_one_step G T p δ hp hδ hg.2 φ hφ hRow x L hQ)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      unfold pathMean
      apply sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left _ ((arrivalLaw G (canonicalArrival T)).nonneg o)
      change (if o≠none then W (o::h) else 0)≤W (o::h)
      split
      · exact le_rfl
      · exact zero_le_one.trans (hLow _)
    · have hk : K h=arrivalPointLaw none := ite_eq_right hg
      rw [hk,pathMean]
      have H : (∑ o,(arrivalPointLaw (none : Arrival (V:=V))).mass o*(if o≠none then W (o::h) else 0))=0 := by
        apply sum_eq_zero
        intro o _
        by_cases ho:o=none <;> simp [arrivalPointLaw,ho]
      rw [H,mul_zero]
      exact zero_le_one.trans (hLow h)
  exact alive_path_exponential_tail K (fun o=>o≠none) W _ hLow hStep n []

end
end JSP960.CriticalQuery.FixedSample
