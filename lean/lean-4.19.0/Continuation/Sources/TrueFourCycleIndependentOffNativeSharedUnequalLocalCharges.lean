module

public import TrueFourCycleIndependentOffNativeNestedOriginalLengths
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Once a formal vertex is already in the parent, exactly one of
the two birth children retains it. Allow both choices at its actual
birth, not at every subsequent step. -/
theorem off_native_actual_anchor_child_unique (t : Offer) (x : ℕ)
    (hx : x∈offExposeEndpoints (degreeGateBirthParent t))
    (p q : Edge) (hp : degreeGateBirthChild t p) (hq : degreeGateBirthChild t q)
    (hxp : x∈offExposeEndpoints p) (hxq : x∈offExposeEndpoints q) :
    p=q := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · rfl
  · simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hx hxp hxq
    have hab := t.ab
    have hbc := t.bc
    omega
  · simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hx hxp hxq
    have hab := t.ab
    have hbc := t.bc
    omega
  · rfl

/-- In the unequal-actual-focus sector the common marked triangle
is determined without a live-row choice, even when earlier paint
has repeated a vertex. This bound concerns the two actual edges,
not formal endpoint distinctness. -/
theorem off_native_actual_distinct_focus_marker_cap
    (T : Finset Offer) (e f : Edge) (h : e≠f) :
    (T.filter (fun τ=>e∈faceEdges τ ∧ f∈faceEdges τ)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro τ hτ σ hσ
  obtain ⟨he,hf⟩ := (Finset.mem_filter.mp hτ).2
  obtain ⟨he',hf'⟩ := (Finset.mem_filter.mp hσ).2
  have hE : e.1∈faceVerts τ ∧ e.2∈faceVerts τ ∧ e.1<e.2 := by
    have hw : e∈τ.edges := mem_faceEdges.mp he
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> simp [faceVerts,τ.ab,τ.bc,τ.ab.trans τ.bc]
  have hF : f.1∈faceVerts τ ∧ f.2∈faceVerts τ ∧ f.1<f.2 := by
    have hw : f∈τ.edges := mem_faceEdges.mp hf
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> simp [faceVerts,τ.ab,τ.bc,τ.ab.trans τ.bc]
  have hEe : e.1∈faceVerts σ ∧ e.2∈faceVerts σ := by
    have hw : e∈σ.edges := mem_faceEdges.mp he'
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> simp [faceVerts]
  have hFf : f.1∈faceVerts σ ∧ f.2∈faceVerts σ := by
    have hw : f∈σ.edges := mem_faceEdges.mp hf'
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> simp [faceVerts]
  have huv : ({e.1,e.2,f.1,f.2}:Finset ℕ).card≥3 := by
    rcases e with ⟨a,b⟩
    rcases f with ⟨c,d⟩
    dsimp only at hE hF h ⊢
    by_cases ha : a=c
    · have hb : b≠d := by intro h'; exact h (Prod.ext ha h')
      subst c
      simp [hb,Ne.symm hb,hE.2.2.ne,hF.2.2.ne,hE.2.2.ne.symm,hF.2.2.ne.symm]
    · by_cases hb : a=d
      · subst d
        have hbc : c<b := hF.2.2.trans hE.2.2
        simp [ha,Ne.symm ha,hE.2.2.ne,hE.2.2.ne.symm,hbc.ne,hbc.ne.symm]
      · have hc : c≠d := hF.2.2.ne
        have hSub : ({a,c,d}:Finset ℕ)⊆{a,b,c,d} := by
          intro z hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz ⊢
          exact hz.elim Or.inl (fun h => Or.inr (Or.inr h))
        have hCard := Finset.card_le_card hSub
        simpa [ha,hb,hc,Ne.symm ha,Ne.symm hb,hc.symm] using hCard
  have hSub₁ : ({e.1,e.2,f.1,f.2}:Finset ℕ)⊆faceVerts τ := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hE.1
    · exact hE.2.1
    · exact hF.1
    · exact hF.2.1
  have hSub₂ : ({e.1,e.2,f.1,f.2}:Finset ℕ)⊆faceVerts σ := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hEe.1
    · exact hEe.2
    · exact hFf.1
    · exact hFf.2
  have hEq₁ := Finset.eq_of_subset_of_card_le hSub₁ (by rw [faceVerts_card]; exact huv)
  have hEq₂ := Finset.eq_of_subset_of_card_le hSub₂ (by rw [faceVerts_card]; exact huv)
  have hSet := hEq₁.symm.trans hEq₂
  have ha : τ.a∈faceVerts σ := hSet ▸ (by simp [faceVerts] : τ.a∈faceVerts τ)
  have hb : τ.b∈faceVerts σ := hSet ▸ (by simp [faceVerts] : τ.b∈faceVerts τ)
  have hc : τ.c∈faceVerts σ := hSet ▸ (by simp [faceVerts] : τ.c∈faceVerts τ)
  simp only [faceVerts,mem_insert,mem_singleton] at ha hb hc
  have hta := τ.ab; have htb := τ.bc; have hsa := σ.ab; have hsb := σ.bc
  have hA : τ.a=σ.a := by omega
  have hB : τ.b=σ.b := by omega
  have hC : τ.c=σ.c := by omega
  cases τ
  cases σ
  simp_all

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
