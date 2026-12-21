module

public import TrueFourCycleNonincidentLiteralLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival JSP960.BookPrivateCavity
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem native_triangle_of_three {x y z : ℕ} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ A : Offer,faceVerts A=({x,y,z}:Finset ℕ) := by
  classical
  rcases lt_or_gt_of_ne hxy with hxy|hyx <;>
    rcases lt_or_gt_of_ne hxz with hxz|hzx <;>
    rcases lt_or_gt_of_ne hyz with hyz|hzy
  · exact ⟨⟨x,y,z,hxy,hyz⟩,rfl⟩
  · exact ⟨⟨x,z,y,hxz,hzy⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · omega
  · exact ⟨⟨z,x,y,hzx,hxy⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · exact ⟨⟨y,x,z,hyx,hxz⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · omega
  · exact ⟨⟨y,z,x,hyz,hzx⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · exact ⟨⟨z,y,x,hzy,hyx⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩

def physicalOrdinaryRim (a b c d : ℕ) : Finset Edge :=
  {edge a b,edge b c,edge c d,edge d a}

/-- Every literal ordered injective four-rim placement and chosen live
pattern supplies the static cells consumed by the original prefix-law
theorem. When the queried rim is ab, its nonincident masks are acd
and bcd, sharing the opposite edge cd. -/
theorem actual_ordinary_rim_supplies_nonincident_cell
    (n a b c d : ℕ) (hA : a<n) (hB : b<n) (hC : c<n) (hD : d<n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (live : Finset Edge) (hLive : live⊆physicalOrdinaryRim a b c d) (he : edge a b∈live) :
    ∃ Z : NativeNonincidentRimCell n live.card,
      Z.roots=({a,b,c,d}:Finset ℕ) ∧ Z.e=edge a b ∧
      Z.rim=physicalOrdinaryRim a b c d ∧ Z.live=live ∧
      faceVerts Z.A.pivot=({a,c,d}:Finset ℕ) ∧ faceVerts Z.B.pivot=({b,c,d}:Finset ℕ) := by
  classical
  obtain ⟨A,hF₁⟩ := native_triangle_of_three hac had hcd
  obtain ⟨B,hF₂⟩ := native_triangle_of_three hbc hbd hcd
  let R : Finset ℕ := {a,b,c,d}
  let e := edge a b
  let f := edge c d
  have hR₁ : faceVerts A∪{b}=R := by
    rw [hF₁]
    ext x
    simp [R,or_left_comm,or_assoc,or_comm]
  have hR₂ : faceVerts B∪{a}=R := by
    rw [hF₂]
    ext x
    simp [R,or_left_comm,or_assoc,or_comm]
  have hIn₁ : faceVerts A⊆R := by rw [←hR₁]; exact Finset.subset_union_left
  have hIn₂ : faceVerts B⊆R := by rw [←hR₂]; exact Finset.subset_union_left
  have hAll : R⊆Finset.range n := by
    intro x hx
    rcases (show x=a∨x=b∨x=c∨x=d from by simpa [R] using hx) with rfl|rfl|rfl|rfl <;>
      exact Finset.mem_range.mpr (by assumption)
  have hOut₁ : b∉faceVerts A := by simp [hF₁,hab.symm,hbc,hbd]
  have hOut₂ : a∉faceVerts B := by simp [hF₂,hab,hac,had]
  have hFace₁ : f∈faceEdges A := edge_mem_faceEdges_iff.mpr
    ⟨by simp [hF₁],by simp [hF₁],hcd⟩
  have hFace₂ : f∈faceEdges B := edge_mem_faceEdges_iff.mpr
    ⟨by simp [hF₂],by simp [hF₂],hcd⟩
  have hFour : ({e.1,e.2,f.1,f.2}:Finset ℕ).card=4 := by
    have pairEnds (u v : ℕ) : ({(edge u v).1,(edge u v).2}:Finset ℕ)={u,v} := by
      rcases le_total u v with hh|hh
      · simp [edge_of_le hh]
      · rw [edge_comm u v,edge_of_le hh]
        ext x; simp [or_comm]
    have hS : ({e.1,e.2,f.1,f.2}:Finset ℕ)=R := by
      calc
        _ = ({e.1,e.2}:Finset ℕ)∪{f.1,f.2} := by
          ext x; simp [or_assoc,or_comm,or_left_comm]
        _ = R := by
          dsimp [e,f]
          rw [pairEnds a b,pairEnds c d]
          ext x; simp [R,or_assoc,or_comm,or_left_comm]
    rw [hS]
    simp [R,hab,hac,had,hbc,hbd,hcd]
  have hE₁ : b=e.1∨b=e.2 := by
    rcases le_total a b with h|h
    · simp [e,edge_of_le h]
    · simp [e,edge_comm a b,edge_of_le h]
  have hE₂ : a=e.1∨a=e.2 := by
    rcases le_total a b with h|h
    · simp [e,edge_of_le h]
    · simp [e,edge_comm a b,edge_of_le h]
  let Z₁ : NativeNonincidentTemplate n R e live :=
    ⟨A,mem_physicalCompleteOffers.mpr (hIn₁.trans hAll),b,hOut₁,hE₁,hR₁,
      f,hFace₁,hFour,hIn₁⟩
  let Z₂ : NativeNonincidentTemplate n R e live :=
    ⟨B,mem_physicalCompleteOffers.mpr (hIn₂.trans hAll),a,hOut₂,hE₂,hR₂,
      f,hFace₂,hFour,hIn₂⟩
  have hFne : f≠e := by
    intro h
    change edge c d=edge a b at h
    rcases edge_eq_iff.mp h with ⟨h1,_⟩|⟨h1,_⟩
    · exact hac h1.symm
    · exact hbc h1.symm
  have hFdistinct : A≠B := fun H=>hOut₁ (by rw [H,hF₂]; simp)
  have hc₁ : edge a c∈faceEdges A := edge_mem_faceEdges_iff.mpr
    ⟨by simp [hF₁],by simp [hF₁],hac⟩
  have hc₂ : edge b d∈faceEdges B := edge_mem_faceEdges_iff.mpr
    ⟨by simp [hF₂],by simp [hF₂],hbd⟩
  have hcR₁ : edge a c∉physicalOrdinaryRim a b c d := by
    simp [physicalOrdinaryRim,edge_eq_iff,hab,hac,had,hbc,hbd,hcd,
      hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
  have hcR₂ : edge b d∉physicalOrdinaryRim a b c d := by
    simp [physicalOrdinaryRim,edge_eq_iff,hab,hac,had,hbc,hbd,hcd,
      hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
  have hCard : (physicalOrdinaryRim a b c d).card≤4 := by
    unfold physicalOrdinaryRim
    have h₁ := Finset.card_insert_le (edge a b) ({edge b c,edge c d,edge d a}:Finset Edge)
    have h₂ := Finset.card_insert_le (edge b c) ({edge c d,edge d a}:Finset Edge)
    have h₃ := Finset.card_insert_le (edge c d) ({edge d a}:Finset Edge)
    rw [Finset.card_singleton] at h₃
    omega
  exact ⟨⟨R,e,physicalOrdinaryRim a b c d,live,rfl,hLive,hCard,he,Z₁,Z₂,
    hFdistinct,f,mem_faceEdges.mp hFace₁,mem_faceEdges.mp hFace₂,hFne,hFne,
    ⟨edge a c,hc₁,hcR₁⟩,⟨edge b d,hc₂,hcR₂⟩⟩,rfl,rfl,rfl,rfl,hF₁,hF₂⟩

end
end JSP960.TrueFourCycle
