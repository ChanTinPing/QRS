module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedCertificate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateForkBit {k l r : ℕ} (D : DegreeGateForkPlanCode k l r) (i : ℕ) : Bool :=
  if h : i < k+l+r then D.1 ⟨i,h⟩ else false

def degreeGateEarlierForkSlots (l j₁ j₂ k : ℕ) : Finset ℕ :=
  range j₁ ∪ (range (j₂-k)).image fun i => l+i

theorem degree_gate_earlier_fork_slots_card (l j₁ j₂ k : ℕ) (h : j₁≤l) :
    (degreeGateEarlierForkSlots l j₁ j₂ k).card=j₁+(j₂-k) := by
  unfold degreeGateEarlierForkSlots
  rw [card_union_of_disjoint,card_range,card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq),card_range]
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hj
  have := mem_range.mp hi
  omega

theorem degree_gate_chart_cut_pattern (A B : List Offer) (k : ℕ) (hA : k≤A.length)
    (hB : k≤B.length) (hAO : A.Pairwise (fun a b => a.c<b.c))
    (hBO : B.Pairwise (fun a b => a.c<b.c)) (q : Offer) :
    ∃ j₁≤A.length, ∃ j₂≤B.length,
      degreeGateBirthAgeIndices (A++B.drop k) q.c =
        degreeGateEarlierForkSlots A.length j₁ j₂ k := by
  obtain ⟨j₁,h₁,h₁'⟩ := degree_gate_earlier_top_prefix hAO q.c
  obtain ⟨j₂,h₂,h₂'⟩ := degree_gate_earlier_top_prefix hBO q.c
  have hAN : A.Nodup := hAO.imp (fun {a b} h (eq : a=b) => by subst b; exact Nat.lt_irrefl _ h)
  have hBN : B.Nodup := hBO.imp (fun {a b} h (eq : a=b) => by subst b; exact Nat.lt_irrefl _ h)
  exact ⟨j₁,h₁,j₂,h₂,degree_gate_birth_age_indices_merge A B q.c j₁ j₂ k hAN hBN hA hB h₁ h₂ h₁' h₂'⟩

theorem degree_gate_actual_fork_matches (T : Finset Offer) (root : ℕ×ℕ)
    (V W : DegreeGateWord) (k : ℕ) (hk : k≤V.length)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState root) none V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState root) none W)
    (hShare : ∀ i<k,DegreeGateSharedIndex V W i)
    (Z : List ℕ) :
    let D := degreeGatePhysicalForkCode root V W k hk
    let F := degreeGatePhysicalForkMergedTrace root V W k
    let J := degreeGateReindexTrace F Z
    degreeGateForkMatches T root V.length W.length k (degreeGateForkBit D) D.2 Z (J.map Prod.snd) (V,W) := by
  intro D F J
  have hLen := degree_gate_fork_merge_labels_length root V W k hk
  let O := degreeGatePhysicalForkMergedLabels root V W k
  refine ⟨rfl,rfl,hV,hW,hShare,?_,rfl,rfl⟩
  change O.map Prod.snd = (List.range (V.length+(W.length-k))).map (degreeGateForkBit D)
  have hXO : O.length=V.length+(W.length-k) := by
    change O.length=k+(V.length-k)+(W.length-k) at hLen
    rw [hLen,Nat.add_sub_of_le hk]
  have hEq := hLen
  change O.length=k+(V.length-k)+(W.length-k) at hEq
  apply List.ext_getElem (by simp [hXO])
  intro i hI hJ
  have hi : i < O.length := by simpa using hI
  have hi' := hEq ▸ hi
  simp only [List.getElem_map,List.getElem_range]
  rw [degreeGateForkBit,dite_eq_left hi']
  rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
