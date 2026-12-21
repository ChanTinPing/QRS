module

public import CriticalQuerySupercriticalBernoulliVariance
public import CriticalQueryActualLateReferencePhysicalCount
public import CriticalQueryActualLateNativeCyclicForestRefinement
public import CriticalQueryActualLateNativeReferenceCyclicConditionalKernel
public import CriticalQueryTrueBatchKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

theorem native_independent_bool_lipschitz_from_single_coordinate
    (B : ℝ) (n : ℕ) (f : Path Bool n→ℝ)
    (hf : ∀ u v : Path Bool n,∀ j : Fin n,
      (∀ i,i≠j → pathEquiv Bool n u i=pathEquiv Bool n v i) → |f u-f v|≤B) :
    nativeIndependentBoolLipschitz n f B := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    constructor
    · intro w
      apply hf (true,w) (false,w) 0
      intro i hi
      exact Fin.cases (fun h=>False.elim (h rfl)) (fun _ _=>rfl) i hi
    · constructor
      all_goals
        apply ih
        intro u v j hu
        apply hf _ _ j.succ
        intro i hi
        revert hi
        refine Fin.cases (fun _=>rfl) (fun s hn=>?_ ) i
        exact hu s (fun h=>hn (congrArg Fin.succ h))

set_option maxHeartbeats 2100000 in
theorem native_bernoulli_bitfield_bounded_variance
    {X : Type*} [Fintype X] [DecidableEq X]
    (p B : ℝ) (hp : 0≤p) (h1 : p≤1) (hB : 0≤B) (f : (X→Bool)→ℝ)
    (hf : ∀ u v : X→Bool,∀ j : X,
      (∀ i,i≠j → u i=v i) → |f u-f v|≤B) :
    nativeFiniteLawVariance (bitField (E:=X) p hp h1) f≤(Fintype.card X:ℝ)*p*(1-p)*B^2 := by
  let n := Fintype.card X
  let e : X≃Fin n := Fintype.equivFin X
  let P := bitField (E:=X) p hp h1
  let R := bitField (E:=Fin n) p hp h1
  let ψ : (X→Bool)→(Fin n→Bool) := fun w=>w ∘ e.symm
  let ϕ := pathEquiv Bool n
  let g : Path Bool n→ℝ := fun w=>f (ϕ w ∘ e)
  have hRe : mapLaw P ψ=R := by
    apply eqLaw_of_mass
    funext w
    rw [←native_eventProb_atom_mass,←native_eventProb_atom_mass,native_eventProb_mapLaw_pullback]
    exact reference_bitfield_reindex e.symm p hp h1 (fun u=>u=w)
  have hPull (u : (X→Bool)→ℝ) :
      pathMean (iid p hp h1 n) (fun w=>u (ϕ w ∘ e))=pathMean P u := by
    rw [←iid_path_law_is_bitfield]
    change pathMean (mapLaw R ϕ.symm) (fun w=>u (ϕ w ∘ e))=_
    rw [←hRe,pathMean_mapLaw,pathMean_mapLaw]
    congr 1
    funext z
    simp only [Function.comp_apply,Equiv.apply_symm_apply,ψ,ϕ]
    congr 1
    funext x
    simp
  have hEq : nativeFiniteLawVariance (iid p hp h1 n) g=nativeFiniteLawVariance P f := by
    unfold nativeFiniteLawVariance
    exact congrArg₂ Sub.sub (hPull (fun w=>f w^2)) (congrArg (fun s : ℝ=>s^2) (hPull f))
  have hL : nativeIndependentBoolLipschitz n g B :=
    native_independent_bool_lipschitz_from_single_coordinate B n g (fun u v j h=>
      hf (ϕ u ∘ e) (ϕ v ∘ e) (e.symm j) (fun i hi=>h (e i)
        (fun he=>hi (e.eq_symm_apply.mpr he))))
  rw [←hEq]
  exact native_independent_bool_variance_bound p hp h1 B hB n g hL

#print axioms native_bernoulli_bitfield_bounded_variance
end
end JSP960.CriticalQuery.FixedSample

