module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemplateMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter Real
open scoped BigOperators Classical Topology
noncomputable section

def degreeGateTripleTemplate (r : ℕ) : Finset Edge :=
  (Finset.univ : Finset (Fin 3 × Fin r)).image fun z => (z.1.val,z.2.val+3)

theorem degree_gate_triple_template_card (r : ℕ) :
    (degreeGateTripleTemplate r).card=3*r := by
  rw [degreeGateTripleTemplate,card_image_of_injective _]
  · simp
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    apply Prod.ext
    · exact Fin.ext (congrArg Prod.fst h)
    · exact Fin.ext (Nat.add_right_cancel (congrArg Prod.snd h))

theorem degree_gate_triple_template_legal (r : ℕ) :
    ∀ e∈degreeGateTripleTemplate r,e.1<e.2 ∧ e.2<r+3 := by
  rintro e he
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp he
  have ha := a.isLt
  have hb := b.isLt
  simp only
  omega

def degreeGateTripleLarge (N r : ℕ) (G : Graph) : Prop :=
  ∃ f : Fin (r+3)→Fin N, Function.Injective f ∧
    ∀ (a : Fin 3) (b : Fin r),
      canonicalEdge (f ⟨a.val,by have := a.isLt; omega⟩).val
        (f ⟨b.val+3,by have := b.isLt; omega⟩).val ∈ G

theorem degree_gate_triple_large_count (N r : ℕ) (G : Graph) :
    (if degreeGateTripleLarge N r G then (1:ℝ) else 0) ≤
      degreeAuxTemplateCount (Finset.univ.filter Function.Injective)
        (degreeAuxPhysicalMotif (N:=N) (v:=r+2) (degreeGateTripleTemplate r)) G := by
  classical
  let A : Finset (Fin (r+3)→Fin N) := Finset.univ.filter Function.Injective
  let F : (Fin (r+3)→Fin N) → Finset Edge := degreeAuxPhysicalMotif (degreeGateTripleTemplate r)
  have hNonneg (f : Fin (r+3)→Fin N) : 0≤degreeAuxSeedPay (F f) G := by
    unfold degreeAuxSeedPay
    split_ifs <;> norm_num
  change _ ≤ ∑ f∈A,degreeAuxSeedPay (F f) G
  split_ifs with hH
  · obtain ⟨f,hInj,hF⟩ := hH
    have hf : f∈A := mem_filter.mpr ⟨mem_univ _,hInj⟩
    have hValid : F f⊆G.toFinset := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp ht
      have ha : a.val<r+3 := by have := a.isLt; omega
      have hb : b.val+3<r+3 := by have := b.isLt; omega
      exact List.mem_toFinset.mpr (by
        simpa [degreeAuxFill,degreeAuxPaint,ha,hb] using hF a b)
    have hPay : degreeAuxSeedPay (F f) G = 1 := by simp [degreeAuxSeedPay,hValid]
    rw [←hPay]
    exact Finset.single_le_sum (fun j _ => hNonneg j) hf
  · exact sum_nonneg (fun f _ => hNonneg f)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
