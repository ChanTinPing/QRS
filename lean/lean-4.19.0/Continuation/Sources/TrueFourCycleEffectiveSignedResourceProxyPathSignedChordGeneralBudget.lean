module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedChordEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Finite cardinal charge for all simple noninduced closed endpoint
words, now summed across the real anchor. This is only used on the
long correction, distinct from repeated-label masks. -/
theorem effective_proxy_signed_chord_general_budget
    {g : Graph} {D : ℝ} (N k : ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hVert : ∀ e∈g.toFinset,e.2<N) :
    let L := k+2
    let I (u : GraphVertex g) := effectivePhysicalSpoke g u
    let A (u : GraphVertex g) := effectivePhysicalLink g u D
    let Y (u : GraphVertex g) := Σ xy : I u×I u,{w : Fin (L+1)→I u //
      w 0=xy.1 ∧ w (Fin.last L)=xy.2 ∧ Function.Injective w ∧
      (∀ j : Fin L,A u (w j.castSucc) (w j.succ)≠0) ∧ A u xy.2 xy.1≠0 ∧
      ¬effectiveProxyWordInduced u hSort w}
    let Z := (Σ u : GraphVertex g,Y u)
    letI : Fintype Z := Fintype.ofFinite Z
    ∀ (f : Z→ℝ) (B : ℝ),0≤B→(∀ z,|f z|≤B) →
      (∑ z : Z,|f z|)≤B*effectiveCountChordedWheels N k g := by
  classical
  intro L I A Y Z f B hB hF
  letI : Fintype Z := Fintype.ofFinite Z
  choose e he using fun u : GraphVertex g=>effective_proxy_signed_chord_endpoint (D:=D) u k hSort
  let F (z : Z) : EffectiveProxyNoninducedOccupiedWord g k D hSort := e z.1 z.2
  have hF' : Function.Injective F := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    have hu : u=v := (he u x).1.symm.trans
      ((congrArg (fun z : EffectiveProxyNoninducedOccupiedWord g k D hSort=>z.val.1) h).trans (he v y).1)
    subst v
    exact Sigma.ext rfl (heq_of_eq ((e u).injective h))
  let X := EffectiveProxyNoninducedOccupiedWord g k D hSort
  have hCount : (Fintype.card Z:ℝ)≤(Fintype.card X:ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective F hF'
  have hX := effective_proxy_noninduced_word_charge N k g D hSort hVert
    (show (0:ℝ)≤B from hB) (fun _ : X=>B) (fun _=>by rw [abs_of_nonneg hB])
  calc
    _ ≤ ∑ _ : Z,B := sum_le_sum fun z _=>hF z
    _ = (Fintype.card Z:ℝ)*B := by simp only [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (Fintype.card X:ℝ)*B := mul_le_mul_of_nonneg_right hCount hB
    _ = ∑ _ : X,|B| := by simp only [sum_const,card_univ,nsmul_eq_mul,abs_of_nonneg hB]
    _ ≤ _ := hX

#print axioms effective_proxy_signed_chord_general_budget
end
end JSP960.TrueFourCycle
