module

public import TrueFourCycleEffectiveShortOccupiedPathCount
public import TrueFourCycleEffectiveSignedResourceProxyPathCoarseLongMass
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeWheelInjection
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 8500000 in
/-- Genuine closed physical path count at arbitrary length. Drop only
the final closing test for this coarse discard. Each retained open
rim contributes D^-1, and the literal unconditioned row cap finances
all label extensions, with no use of a fixed-length moment. -/
theorem effective_proxy_closed_roster_weighted_count
    (N k : ℕ) (g : Graph) {D : ℝ} (hD : 0<D)
    (hS : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<N)
    (hV : Fintype.card (GraphVertex g)≤N)
    (hRow : ∀ u : GraphVertex g,∀ x,∑ y,effectivePhysicalLink g u D x y≤2) :
    (Fintype.card (effectivePhysicalClosedPath g k D):ℝ)*(D⁻¹)^(k+2) ≤
      (N:ℝ)^2*2^(k+2:ℕ) := by
  classical
  let L := k+2
  let I (u : GraphVertex g) := effectivePhysicalSpoke g u
  let P (u : GraphVertex g) := {p : Fin (L+1)↪I u //
    ∀ i,effectivePhysicalLink g u D (p i) (p (rimNext i))≠0}
  have hLocal (u : GraphVertex g) :
      (Fintype.card (P u):ℝ)*(D⁻¹)^L≤(N:ℝ)*2^L := by
    let B := effectivePhysicalLink g u D
    let F (y : I u×(Fin L→I u)) :=
      ∏ j : Fin L,effectiveWalkStep (fun _=>B) y.1 y.2 j 0
    let f (p : P u) : I u×(Fin L→I u) := (p.val 0,fun j=>p.val j.succ)
    have hInj : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      apply Function.Embedding.ext
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) j
    let ι : P u↪I u×(Fin L→I u) := ⟨f,hInj⟩
    have hB (a b : I u) : 0≤B a b := by
      unfold B effectivePhysicalLink
      split <;> positivity
    have hF (p : P u) : F (ι p)=(D⁻¹)^L := by
      have hP : (Fin.cons (α:=fun _ : Fin (L+1)=>I u)
          (p.val 0) (fun j=>p.val j.succ))=p.val := by
        funext i
        refine Fin.cases ?_ (fun j=>?_) i <;> simp
      unfold F effectiveWalkStep
      change (∏ j : Fin L,B ((Fin.cons (α:=fun _ : Fin (L+1)=>I u)
        (p.val 0) (fun j=>p.val j.succ)) j.castSucc) (p.val j.succ))=_
      rw [hP]
      have hNext (j : Fin L) : rimNext j.castSucc=j.succ := by
        unfold rimNext
        rw [dite_eq_left (show j.castSucc.val + 1 < k + 3 from Nat.succ_lt_succ j.isLt)]
        rfl
      have hW (j : Fin L) : B (p.val j.castSucc) (p.val j.succ)=D⁻¹ := by
        have h := p.property j.castSucc
        rw [hNext] at h
        unfold B effectivePhysicalLink
        split
        · rfl
        · rename_i hz
          exfalso
          apply h
          unfold effectivePhysicalLink
          exact ite_eq_right hz
      simp only [hW,prod_const,card_univ,Fintype.card_fin]
    calc
      _ = ∑ p : P u,F (ι p) := by simp only [hF,sum_const,card_univ,nsmul_eq_mul]
      _ = ∑ y∈(univ : Finset (P u)).map ι,F y := (sum_map _ _ _).symm
      _ ≤ ∑ y : I u×(Fin L→I u),F y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _=>
          prod_nonneg (fun j _=>hB _ _))
      _ = ∑ x : I u,∑ y : Fin L→I u,F (x,y) := Fintype.sum_prod_type F
      _ ≤ ∑ _x : I u,(2:ℝ)^L :=
        sum_le_sum fun x _=>effective_proxy_coarse_open_word_mass B hB (hRow u) L x
      _ ≤ _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast effective_physical_spoke_card_le N g u hS hN) (by positivity)
  have hCard : (Fintype.card (effectivePhysicalClosedPath g k D):ℝ) =
      ∑ u : GraphVertex g,(Fintype.card (P u):ℝ) := by
    change (Fintype.card (Σ u,P u):ℝ)=_
    rw [Fintype.card_sigma,Nat.cast_sum]
  rw [hCard,sum_mul]
  refine (sum_le_sum fun u _=>hLocal u).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have H := mul_le_mul_of_nonneg_right (show (Fintype.card (GraphVertex g):ℝ)≤N by exact_mod_cast hV)
    (show 0≤(N:ℝ)*2^L by positivity)
  exact H.trans_eq (by unfold L;ring)

#print axioms effective_proxy_closed_roster_weighted_count
end
end JSP960.TrueFourCycle
