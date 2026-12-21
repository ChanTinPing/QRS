module

public import CriticalQueryTrueResidualSimplePathsOldSingle
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open scoped Classical
noncomputable section

theorem p3_old_short_labelled_word_count
    {n s : ℕ} {σ D : ℝ} {g : Graph} (z x w : Fin n)
    (hD : 0≤D)
    (W : Finset (ℕ×ℕ×List Offer))
    (hW : ∀ j∈W,P3OldShortWordChart g s σ D z x w j.1 j.2.1 j.2.2) :
    (W.card:ℝ)≤((s+4:ℕ):ℝ)^(2*s)*(n:ℝ)^σ*D^(s+1) := by
  classical
  let R := p3MarkerRoots s
  let ρ := p3MarkerPins (s:=s) z x w
  let E (c : P3MarkerCode s) := pathRoleEdges s c.1 c.2
  let Y := (n:ℝ)^σ*D^(s+1)
  let G := (univ : Finset (P3MarkerCode s)).filter
    (fun c=>t4RootedTemplateCount R ρ (E c) g < Y)
  let J := G.sigma (fun c=>degreePositiveChartEmbeddings R ρ (E c) g)
  let decode (c : P3MarkerCode s) (f : Fin (s+4)→Fin n) :=
    ((f ⟨2,by omega⟩).val,(f ⟨3,by omega⟩).val,p3MarkerDecode c f)
  have hc (w : W) : ∃ j∈J,(w.val.1,w.val.2.1,w.val.2.2.map faceVerts)=decode j.1 j.2 := by
    obtain ⟨C,f,hu,hv,hf,hEq,hY⟩:=hW _ w.2
    refine ⟨⟨C,f⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hY⟩,hf⟩,?_⟩
    exact Prod.ext hu.symm (Prod.ext hv.symm hEq)
  let F (w : W) : J := ⟨Classical.choose (hc w),(Classical.choose_spec (hc w)).1⟩
  have hI : Function.Injective F := by
    intro a b e
    have ea := (Classical.choose_spec (hc a)).2
    have eb := (Classical.choose_spec (hc b)).2
    change _=decode (F a).val.1 (F a).val.2 at ea
    change _=decode (F b).val.1 (F b).val.2 at eb
    have h := ea.trans (e.symm ▸ eb.symm)
    apply Subtype.ext
    exact Prod.ext (congrArg (fun t : ℕ×ℕ×List (Finset ℕ)=>t.1) h) (Prod.ext (congrArg (fun t : ℕ×ℕ×List (Finset ℕ)=>t.2.1) h)
      (degree_offer_face_tape_injective (congrArg (fun t : ℕ×ℕ×List (Finset ℕ)=>t.2.2) h)))
  have hWJ := Fintype.card_le_of_injective F hI
  simp only [Fintype.card_coe] at hWJ
  have hG := card_le_univ G
  have hN : Fintype.card (P3MarkerCode s)=(s+4)^(2*s) := by
    simp only [P3MarkerCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [show 2*s=s+s by omega,pow_add]
  rw [hN] at hG
  have hPos : 0≤Y := by unfold Y; positivity
  calc
    _≤(J.card:ℝ) := by exact_mod_cast hWJ
    _=∑ C∈G,t4RootedTemplateCount R ρ (E C) g := by
      change ((G.sigma _).card:ℝ)=_
      rw [card_sigma,Nat.cast_sum]
      simp_rw [degree_positive_chart_card]
    _≤(G.card:ℝ)*Y := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=G) fun k hk=>(mem_filter.mp hk).2.le)
    _≤((s+4:ℕ):ℝ)^(2*s)*Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hPos
    _=_ := by unfold Y; ring

end
end JSP960.TerminalDegreeAdaptive.ManySpines

