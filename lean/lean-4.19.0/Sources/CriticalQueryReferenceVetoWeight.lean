module

public import CriticalQueryReferenceTriangleDiscoveries
public import CriticalQueryReferenceVetoConditional
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section
variable {V State : Type*} [Fintype V] [DecidableEq V]

noncomputable def vetoWeight {α : Type*} (F : α→Prop) (x : α) : ℝ := by
  classical
  exact if F x then 1 else 0

theorem mean_vetoWeight {α : Type*} [Fintype α] (p : FiniteLaw α) (F : α→Prop) :
    mean p (vetoWeight F)=eventProb p F := by
  classical
  unfold mean eventProb vetoWeight
  apply sum_congr rfl
  intro x _
  by_cases h : F x <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem erTriangleFree_mono {S R : Finset V} (h : S⊆R) (x : Finset V→Bool)
    (ht : erTriangleFree R x) : erTriangleFree S x := by
  intro t ht'
  exact ht t (mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht').1.trans h,(mem_powersetCard.mp ht').2⟩)

omit [Fintype V] in
theorem missing_veto_triangle (R D : Finset V) (x : Finset V→Bool)
    (hR : ¬erTriangleFree R x) (hD : erTriangleFree (R\D) x) :
    ∃ t∈triangleRoster R,allPresent (triangleMask t) x∧¬Disjoint t D := by
  classical
  by_contra! h
  apply hR
  intro t ht hx
  have hDis : Disjoint t D := h t ht hx
  have hsub : t⊆R\D := by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_powersetCard.mp ht).1 hv,fun hu => (disjoint_left.mp hDis) hv hu⟩
  exact hD t (mem_powersetCard.mpr ⟨hsub,(mem_powersetCard.mp ht).2⟩) hx

set_option maxHeartbeats 2400000 in
theorem er_veto_remainder_conditioned_tv (F : AnchoredExposure V (Finset V) State)
    (hF : ∀ e,F.vertices e=e) (R : Finset V) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (n : ℕ) (s : State) (K : ℕ) (hK : ∀ x,(F.discovered (F.run x n s)).card≤K)
    (hPos : 0<eventProb (bitField (E:=Finset V) q hp hq) (erTriangleFree R)) :
    let p := bitField (E:=Finset V) q hp hq
    let A := vetoWeight (erTriangleFree R)
    let B := vetoWeight (fun x => erTriangleFree (R\F.discovered (F.run x n s)) x)
    EventTVBound (tiltedMass p A) (tiltedMass p B)
      ((q^3*(K:ℝ)*(R.card.choose 2:ℝ))/eventProb p (erTriangleFree R)) := by
  classical
  let p := bitField (E:=Finset V) q hp hq
  let A := vetoWeight (erTriangleFree R)
  let B := vetoWeight (fun x => erTriangleFree (R\F.discovered (F.run x n s)) x)
  let bad := fun x => ∃ t∈triangleRoster R,allPresent (triangleMask t) x∧F.hits t n s x
  have hA : mean p A=eventProb p (erTriangleFree R) := mean_vetoWeight p _
  have hAm : 0<mean p A := hA.symm ▸ hPos
  have hB : ∀ x,0≤B x := by intro x; unfold B vetoWeight; split <;> norm_num
  have hMono : ∀ x,A x≤B x := by
    intro x
    unfold A B vetoWeight
    by_cases h : erTriangleFree R x
    · simp [h,erTriangleFree_mono sdiff_subset x h]
    · simp [h]; split <;> norm_num
  have hBm : 0<mean p B := hAm.trans_le
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hMono x) (p.nonneg x))
  have e : mean p (fun x => |A x-B x|)≤eventProb p bad := by
    unfold mean eventProb
    apply sum_le_sum
    intro x _
    by_cases hA₀ : erTriangleFree R x
    · have hB₀ := erTriangleFree_mono (S:=R\F.discovered (F.run x n s)) sdiff_subset x hA₀
      simp [A,B,vetoWeight,hA₀,hB₀]; split <;> simp [p.nonneg]
    · by_cases hB₀ : erTriangleFree (R\F.discovered (F.run x n s)) x
      · have hBad : bad x := missing_veto_triangle _ _ _ hA₀ hB₀
        simp [A,B,vetoWeight,hA₀,hB₀,hBad]
      · simp [A,B,vetoWeight,hA₀,hB₀]; split <;> simp [p.nonneg]
  have e' := e.trans (er_discovered_triangle_veto_loss F hF R q hp hq n s K hK)
  dsimp only
  rw [←hA]
  exact nearby_conditioning_tv p A B _ hAm hBm hB e'

end
end JSP960.CriticalQuery.Reference
