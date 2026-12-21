module

public import CriticalQueryOrderedChildRanks
public import CriticalQueryActualLateExactPrefixTF
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

/-- Label by one independent uniform permutation after the two blocks
have been joined. The output law depends only on the underlying graph,
not its BFS discovery order. -/
def uniformlyRelabelPairs {I : Type*} [Fintype I] [DecidableEq I]
    (E : Finset (I×I)) : FiniteLaw (Finset (I×I)) :=
  mapLaw (uniformFinite (Equiv.Perm I)) (fun σ=>E.image (Prod.map σ σ))

theorem uniformly_relabel_already_permuted {I : Type*} [Fintype I] [DecidableEq I]
    (E : Finset (I×I)) (τ : Equiv.Perm I) :
    uniformlyRelabelPairs (E.image (Prod.map τ τ))=uniformlyRelabelPairs E := by
  let X := Equiv.Perm I
  let e : X≃X := {
    toFun := fun σ=>τ.trans σ
    invFun := fun σ=>τ.symm.trans σ
    left_inv := by intro σ; ext i; exact congrArg σ (τ.apply_symm_apply i)
    right_inv := by intro σ; ext i; exact congrArg σ (τ.symm_apply_apply i) }
  have he : mapLaw (uniformFinite X) e=uniformFinite X := by
    apply uniform_map_from_fibre_permutations
    intro a b
    let κ : X≃X := Equiv.swap (e.symm a) (e.symm b)
    refine ⟨κ,fun z=>?_⟩
    have hu : κ (e.symm a)=e.symm b := Equiv.swap_apply_left _ _
    calc
      e (κ z)=b ↔ κ z=e.symm b := e.apply_eq_iff_eq_symm_apply
      _ ↔ κ z=κ (e.symm a) := by rw [hu]
      _ ↔ z=e.symm a := κ.injective.eq_iff
      _ ↔ e z=a := e.apply_eq_iff_eq_symm_apply.symm
  let g := fun (σ : X)=>E.image (Prod.map σ σ)
  calc
    _=mapLaw (mapLaw (uniformFinite X) e) g := by
      rw [map_comp_law]
      unfold uniformlyRelabelPairs
      congr 1
      funext σ
      rw [image_image]
      rfl
    _=_ := by rw [he]; rfl

/-- Push out fine host labels after filling the residual with a kernel
that depends only on the visible stopped transcript. -/
theorem map_fine_join_to_visible {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FiniteLaw X) (p : X→A) (Q : A→FiniteLaw B) :
    mapLaw (join P (fun x=>Q (p x))) (fun z=>(p z.1,z.2))=join (mapLaw P p) Q := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
  exact (pathMean_mapLaw P p (fun a=>pathMean (Q a) (fun b=>f (a,b)))).symm

/-- Typed finite glue: two possibly unrelated fine histories have
nearby visible prefix laws, and their conditional residuals are close
(on average) to one shared visible kernel. Assemble and relabel only
after the two disjoint pieces have been joined. -/
theorem critical_whole_graph_glue
    {X Y A B Z : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq Z]
    (P : FiniteLaw X) (Q : FiniteLaw Y) (p : X→A) (q : Y→A)
    (PResidual : X→FiniteLaw B) (QResidual : Y→FiniteLaw B) (K : A→FiniteLaw B)
    (assemble : A×B→Z) (E η ζ : ℝ)
    (hPrefix : halfMassL1 (mapLaw P p) (mapLaw Q q)≤E)
    (hP : pathMean P (fun x=>halfMassL1 (PResidual x) (K (p x)))≤η)
    (hQ : pathMean Q (fun y=>halfMassL1 (QResidual y) (K (q y)))≤ζ) :
    halfMassL1 (mapLaw (join P PResidual) (fun z=>assemble (p z.1,z.2)))
      (mapLaw (join Q QResidual) (fun z=>assemble (q z.1,z.2)))≤η+E+ζ := by
  let A₀ := mapLaw (join P PResidual) (fun z=>(p z.1,z.2))
  let B₀ := mapLaw (join Q QResidual) (fun z=>(q z.1,z.2))
  let A₁ := join (mapLaw P p) K
  let B₁ := join (mapLaw Q q) K
  have hA : halfMassL1 A₀ A₁≤η := by
    change halfMassL1 A₀ (join (mapLaw P p) K)≤η
    rw [←map_fine_join_to_visible P p K]
    apply (halfMassL1_mapLaw_contraction _ _ _).trans
    exact (halfMassL1_join P P PResidual (fun x=>K (p x))).trans
      (by simpa only [show halfMassL1 P P=0 by simp [halfMassL1],zero_add] using hP)
  have hB0 : halfMassL1 B₀ B₁≤ζ := by
    change halfMassL1 B₀ (join (mapLaw Q q) K)≤ζ
    rw [←map_fine_join_to_visible Q q K]
    exact (halfMassL1_mapLaw_contraction _ _ _).trans ((halfMassL1_join Q Q QResidual
      (fun y=>K (q y))).trans (by simpa only [show halfMassL1 Q Q=0 by simp [halfMassL1],zero_add] using hQ))
  have hB : halfMassL1 B₁ B₀≤ζ := by
    have hS : halfMassL1 B₁ B₀=halfMassL1 B₀ B₁ := by
      unfold halfMassL1
      simp_rw [abs_sub_comm (B₁.mass _) (B₀.mass _)]
    exact hS.trans_le hB0
  have hAB : halfMassL1 A₁ B₁≤E := by
    apply (halfMassL1_join _ _ _ _).trans
    have hz : ∀ a,halfMassL1 (K a) (K a)=0 := by intro a; simp [halfMassL1]
    simp only [hz,finite_path_mean_const,add_zero]
    exact hPrefix
  have hJoin : halfMassL1 A₀ B₀≤η+E+ζ := by
    have hh := (halfMassL1_triangle A₀ A₁ B₀).trans
      (add_le_add hA ((halfMassL1_triangle A₁ B₁ B₀).trans (add_le_add hAB hB)))
    exact hh.trans_eq (by ring)
  simpa only [A₀,B₀,map_comp_law,Function.comp_apply] using
    (halfMassL1_mapLaw_contraction A₀ B₀ assemble).trans hJoin

#print axioms uniformly_relabel_already_permuted
#print axioms critical_whole_graph_glue
end
end JSP960.CriticalQuery.FixedSample
