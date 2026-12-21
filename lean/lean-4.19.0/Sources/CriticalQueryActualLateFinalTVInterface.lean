module

public import CriticalQueryActualLateGraphGlue
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem half_mass_l1_same_source_agree_except
    {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (P : FiniteLaw X) (f g : X→A) (bad : X→Prop)
    (h : ∀ x,¬bad x→f x=g x) :
    halfMassL1 (mapLaw P f) (mapLaw P g)≤probability P bad := by
  classical
  apply halfMassL1_le_of_EventTV
  intro S
  change |(∑ x∈S,pushMass f P.mass x)-(∑ x∈S,pushMass g P.mass x)| ≤ _
  rw [eventMass_pushMass,eventMass_pushMass]
  simp only [sum_filter,mem_univ,true_and]
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold probability
  apply sum_le_sum
  intro x _
  by_cases hx : bad x
  · by_cases hf : f x∈S <;> by_cases hg : g x∈S <;> simp [hf,hg,hx,P.nonneg x,abs_of_nonneg (P.nonneg x)]
  · rw [h x hx]
    simp [hx]

def applyFiniteRandomKernel {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (P : FiniteLaw X) (K : X→FiniteLaw A) : FiniteLaw A :=
  mapLaw (join P K) Prod.snd

theorem mass_l1_common_random_kernel_contracts
    {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (P Q : FiniteLaw X) (K : X→FiniteLaw A) :
    halfMassL1 (applyFiniteRandomKernel P K) (applyFiniteRandomKernel Q K)≤halfMassL1 P Q := by
  apply (halfMassL1_mapLaw_contraction _ _ _).trans
  have hZ : ∀ z,halfMassL1 (K z) (K z)=0 := by intro z; simp [halfMassL1]
  simpa only [hZ,finite_path_mean_const,add_zero] using halfMassL1_join P Q K K

theorem probability_join_first_marginal
    {X Y : Type*} [Fintype X] [Fintype Y] (P : FiniteLaw X) (K : X→FiniteLaw Y) (b : X→Prop) :
    probability (join P K) (fun z=>b z.1)=probability P b := by
  classical
  rw [probability_join]
  unfold probability
  apply sum_congr rfl
  intro x _
  by_cases hx : b x
  · simp [hx,(K x).total]
  · simp [hx]

/-- Finite endpoint for the two whole-graph laws: after literal graph
reconstruction on successful stops, no extra error comes from forgetting
the fine history or independently choosing the final vertex names. -/
theorem actual_critical_whole_graph_tv_from_spliced_remainder
    {X Y A B Z L : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype Z] [Fintype L] [DecidableEq A] [DecidableEq B] [DecidableEq Z] [DecidableEq L]
    (P : FiniteLaw X) (Q : FiniteLaw Y) (p : X→A) (q : Y→A)
    (PResidual : X→FiniteLaw B) (QResidual : Y→FiniteLaw B) (K : A→FiniteLaw B)
    (readP : X×B→Z) (readQ : Y×B→Z) (assemble : A×B→Z) (randomRelabel : Z→FiniteLaw L)
    (badP : X→Prop) (badQ : Y→Prop) (E η ζ β γ : ℝ)
    (hPrefix : EventTVBound (mapLaw P p).mass (mapLaw Q q).mass E)
    (hP : pathMean P (fun x=>halfMassL1 (PResidual x) (K (p x)))≤η)
    (hQ : pathMean Q (fun y=>halfMassL1 (QResidual y) (K (q y)))≤ζ)
    (hPB : probability P badP≤β) (hQB : probability Q badQ≤γ)
    (hRP : ∀ z : X×B,¬badP z.1 → readP z=assemble (p z.1,z.2))
    (hRQ : ∀ z : Y×B,¬badQ z.1 → readQ z=assemble (q z.1,z.2)) :
    EventTVBound
      (applyFiniteRandomKernel (mapLaw (join P PResidual) readP) randomRelabel).mass
      (applyFiniteRandomKernel (mapLaw (join Q QResidual) readQ) randomRelabel).mass
      (β+η+E+ζ+γ) := by
  let A₀ := mapLaw (join P PResidual) readP
  let B₀ := mapLaw (join Q QResidual) readQ
  let A₁ := mapLaw (join P PResidual) (fun z=>assemble (p z.1,z.2))
  let B₁ := mapLaw (join Q QResidual) (fun z=>assemble (q z.1,z.2))
  have hp : halfMassL1 A₀ A₁≤β := by
    refine (half_mass_l1_same_source_agree_except _ _ _ (fun z=>badP z.1) hRP).trans ?_
    rwa [probability_join_first_marginal]
  have hq : halfMassL1 B₁ B₀≤γ := by
    refine (half_mass_l1_same_source_agree_except _ _ _ (fun z=>badQ z.1)
      (fun z hz=>(hRQ z hz).symm)).trans ?_
    rwa [probability_join_first_marginal]
  have hTV := critical_whole_graph_glue P Q p q PResidual QResidual K assemble E η ζ
    (halfMassL1_le_of_EventTV _ _ E hPrefix) hP hQ
  have hF := (halfMassL1_triangle A₀ A₁ B₀).trans
    (add_le_add hp ((halfMassL1_triangle A₁ B₁ B₀).trans (add_le_add hTV hq)))
  have hR : halfMassL1 (applyFiniteRandomKernel A₀ randomRelabel)
      (applyFiniteRandomKernel B₀ randomRelabel)≤β+η+E+ζ+γ :=
    (mass_l1_common_random_kernel_contracts A₀ B₀ randomRelabel).trans
      (hF.trans_eq (by ring))
  exact fun S=>(eventTV_of_halfMassL1 _ _ S).trans hR

#print axioms actual_critical_whole_graph_tv_from_spliced_remainder
end
end JSP960.CriticalQuery.FixedSample
