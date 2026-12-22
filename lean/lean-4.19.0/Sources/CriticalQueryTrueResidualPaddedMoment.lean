module

public import CriticalQueryTrueResidualActualComponentTail
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A : Type*} [Fintype A]

def aliveCount (alive : A→Prop) [DecidablePred alive] : (n : ℕ)→Path A n→ℕ
  | 0,_ => 0
  | n+1,w => (if alive w.1 then 1 else 0)+aliveCount alive n w.2

theorem padded_path_exponential_moment (K : List A→FiniteLaw A)
    (alive : A→Prop) [DecidablePred alive] (V : List A→ℝ) (θ : ℝ)
    (hV : ∀ h,1≤V h)
    (hStep : ∀ h,pathMean (K h) (fun o=>Real.exp (if alive o then θ else 0)*V (o::h))≤V h)
    (n : ℕ) (h : List A) :
    pathMean (pathLaw K h n) (fun w=>Real.exp (θ*(aliveCount alive n w:ℝ)))≤V h := by
  classical
  have H (n : ℕ) (h : List A) :
      pathMean (pathLaw K h n)
        (fun w=>Real.exp (θ*(aliveCount alive n w:ℝ))*V (finalHistory n h w))≤V h := by
    induction n generalizing h with
    | zero =>
      simp only [aliveCount,finalHistory,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,pathMean,
        ←sum_mul,(pathLaw K h 0).total,le_refl]
    | succ n ih =>
      erw [pathLaw,pathMean_join_exact]
      have hExp (o : A) (w : Path A n) :
          Real.exp (θ*(aliveCount alive (n+1) (o,w):ℝ)) =
            Real.exp (if alive o then θ else 0)*Real.exp (θ*(aliveCount alive n w:ℝ)) := by
        erw [aliveCount,Nat.cast_add,mul_add,Real.exp_add]
        by_cases ho : alive o <;> simp [ho]
      simp_rw [hExp,finalHistory]
      have hLift (o : A) :
          pathMean (pathLaw K (o::h) n)
            (fun w=>Real.exp (if alive o then θ else 0)*Real.exp (θ*(aliveCount alive n w:ℝ))*
              V (finalHistory n (o::h) w)) =
            Real.exp (if alive o then θ else 0)*pathMean (pathLaw K (o::h) n)
              (fun w=>Real.exp (θ*(aliveCount alive n w:ℝ))*V (finalHistory n (o::h) w)) := by
        unfold pathMean
        rw [mul_sum]
        exact sum_congr rfl (fun _ _=>by ring)
      simp_rw [hLift]
      apply le_trans _ (hStep h)
      unfold pathMean
      exact sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ih (o::h)) (Real.exp_nonneg _)) ((K h).nonneg o))
  apply le_trans _ (H n h)
  unfold pathMean
  exact sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_nonneg _) (hV _))
    ((pathLaw K h n).nonneg w))

end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Keeping the stopped paths at their final weight (instead of
discarding them as in the killed tail) retains the O(δ) excess needed
for the sharp rooted second moment. -/
theorem true_component_exact_slice_exp_moment
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x)
    (n Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hRoom : n*Δ<T₀.state.unseen.card)
    (hRate : (T₀.quota:ℝ)/(T₀.state.unseen.card-n*Δ:ℕ)≤p) :
    pathMean (pathLaw (trueComponentKernel G T₀) [] n)
      (fun w=>Real.exp (δ^2/256*(aliveCount (fun o : Arrival (V:=V)=>o≠none) n w:ℝ)))≤
      siteQueuePotential φ δ T₀ := by
  classical
  rw [←trueComponent_guarded_eq_ordinary G T₀ n Δ hOne hΔ hRoom p hRate]
  let K := trueComponentGuardedKernel G p T₀
  let W := fun h=>siteQueuePotential φ δ (canonicalHistory G T₀ h)
  apply padded_path_exponential_moment K _ W _ (fun h=>siteQueuePotential_lower φ δ hδ hφ _)
  intro h
  let T := canonicalHistory G T₀ h
  by_cases hg : T.state.queue.current≠[] ∧ (T.quota:ℝ)/T.state.unseen.card≤p
  · have hk : K h=arrivalLaw G (canonicalArrival T) := ite_eq_left hg
    rw [hk]
    obtain ⟨x,L,hQ⟩ := List.exists_cons_of_ne_nil hg.1
    have H := canonical_site_potential_one_step G T p δ hp hδ hg.2 φ hφ hRow x L hQ
    change pathMean (arrivalLaw G (canonicalArrival T))
      (fun o=>Real.exp (if o≠none then δ^2/256 else 0)*siteQueuePotential φ δ (canonicalAdvance G T o))≤
       siteQueuePotential φ δ T
    rw [canonicalArrival,hQ,arrivalLaw,pathMean_mapLaw]
    simp only [Function.comp_def,ne_eq,Option.some_ne_none,not_false_eq_true,ite_true]
    simp only [canonicalArrival,hQ,arrivalLaw,pathMean_mapLaw,Function.comp_def] at H
    unfold pathMean at H ⊢
    rw [mul_sum] at H
    convert H using 1
    exact sum_congr rfl (fun _ _=>by ring)
  · have hk : K h=arrivalPointLaw none := ite_eq_right hg
    rw [hk,pathMean]
    have hNone : canonicalAdvance G T none=T := by cases he:T.state.queue.current <;> simp [canonicalAdvance,he]
    have H :
      (∑ o,(arrivalPointLaw (none : Arrival (V:=V))).mass o*
        (Real.exp (if o≠none then δ^2/256 else 0)*W (o::h)))=W h := by
      rw [sum_eq_single none]
      · have he : W (none::h)=W h := congrArg (siteQueuePotential φ δ) hNone
        simp [arrivalPointLaw,he]
      · intro o _ ho
        simp [arrivalPointLaw,ho]
      · simp
    exact H.le

end
end JSP960.CriticalQuery.FixedSample
