module

public import RemovalTerminalLawEarlyTrackingBFLRoleFarFeedback
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival BookPrivateCavity

set_option maxHeartbeats 3100000 in
theorem bflRole_actual_far_terminal
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈z.graph,e.1<e.2)
    (u f : List LadderLetter) (c : LadderLetter) (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hrun : ladderRun emptyLadder u=some s) (hc : ladderStep s c=some t)
    (hW : BFLBoundedWord M (u++[c])) (hShape : u++[c]=f++[.escape,.one])
    (dLo dHi cLo cHi J : ℕ) (hJ : t.last+1≤J)
    (H : BFLForwardHostBounds (N:=N) z.graph dLo dHi cLo cHi)
    (κ r η σ : ℝ)
    (hp : 0<p z.index) (hζ : 0<ζ z.index) (hη : 0≤η) (hη' : η≤1) (hr : 0≤r)
    (hκ : 0≤κ)
    (hLd : (1-η)*((N:ℝ)*p z.index)≤((dLo-J:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*(p z.index)^2)≤((cLo-J:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p z.index))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*(p z.index)^2))
    (hK : ∀ e∈z.graph,|((trackingWedges T z.graph e).card:ℝ)-κ|≤r)
    (hWidth : ∀ l,BFLBoundedWord M l→ζ z.index*(l.length:ℝ)*(3:ℝ)^(3*M)≤1/512)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1)
    (hSign : 0≤σ*((bflRootedCopies t ht.1 N a b z.graph:ℝ)-
      ((N:ℝ)*(p z.index)^c.edgeCount)*(bflRootedCopies s hs.1 N a b z.graph:ℝ))) :
    let W := (bflRootedCopies t ht.1 N a b z.graph:ℝ)
    let S := bflTemplateScale N (p z.index) t
    let B := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))*ζ z.index*S
    let q := (N:ℝ)*(p z.index)^2
    ∃ F : ℝ,|bflRoleNumerator t ht.1 N a b T z.graph (f.length+1,t.last)-κ*W-F|
      ≤8*r*η*S+((t.last+1:ℝ)+|κ-q|)*W ∧ -(1+(1/64:ℝ))*κ*B/3≤σ*F := by
  have HShape : u.concat c=(f++[LadderLetter.escape]).concat .one := by simpa [List.concat_eq_append,List.append_assoc] using hShape
  obtain ⟨hu,hc₀⟩ := List.concat_inj.mp HShape
  subst u
  subst c
  have hWF : BFLBoundedWord M f :=
    BFLBoundedWord_prefix M hM f [.escape,.one] (by simpa [List.append_assoc] using hW)
  obtain ⟨v,hv⟩ := ladderWordAllowed_constructor f hWF.1
  have hvG := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hv).1
  have hsEq : s=regularRoleProxy v := Option.some.inj
    (hrun.symm.trans ((bflRole_regular_proxies_run f v hv).1))
  subst s
  have htEq : t=bflRole_initialSeed v := by
    have H : ladderStep (regularRoleProxy v) .one=some (bflRole_initialSeed v) := by
      simp [ladderStep,regularRoleProxy,bflRole_initialSeed,ladderAppend]
    exact Option.some.inj (hc.symm.trans H)
  subst t
  have hJ' : v.last+3≤J := hJ
  have hWP : BFLBoundedWord M (f++[.escape]) :=
    BFLBoundedWord_prefix M hM _ [.one] hW
  have vLen := (ladder_count_exponents v f hv).1
  have Hf := bflRole_initial_far_before_exit hM p ζ z a b hab T hT hg v hvG f hv
    (by simpa [List.append_assoc] using hW) dLo dHi cLo cHi J hJ' H κ r η σ hp hζ hη hη' hr
    hκ hLd hLc hUd hUc hK (hWidth _ hWP) hGood hSign
  dsimp only at Hf ⊢
  rw [show f.length+1=v.last by omega]
  obtain ⟨F,ha,hb⟩ := Hf
  refine ⟨F,ha.trans ?_,?_⟩
  · have hL : ((bflRole_initialSeed v).last:ℝ)=(v.last:ℝ)+2 := by
      simp [bflRole_initialSeed,ladderAppend]
      ring
    rw [hL]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  · simpa [List.append_assoc] using hb

end JSP960.RemovalTerminalLaw
