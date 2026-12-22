module

public import BookPrivateCavitySameMStaticTrueDegreeAuxChain
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

def degreeAuxSeedPay (F : Finset Edge) (g : Graph) : ℝ :=
  if F⊆g.toFinset then 1 else 0

theorem degreeAuxSeed_failed (T : Finset Offer) (good : ℕ→Graph→Prop)
    (F : Finset Edge) (n i : ℕ) (z : DegreeAuxState) (h : ¬F⊆z.graph.toFinset) :
    degreeAuxMean T good (degreeAuxSeedPay F) n i z=0 := by
  induction n generalizing i z with
  | zero => simp [degreeAuxMean,degreeAuxSeedPay,h]
  | succ n ih =>
    unfold degreeAuxMean
    dsimp only
    have hx (t : DegreeAuxMove) : ¬F⊆(degreeAuxAdvance z t).graph.toFinset :=
      fun ht=>h (ht.trans (degree_aux_advance_subset z t))
    simp only [ih _ _ (hx _),sum_const_zero,zero_div]

def degreeAuxStepProduct (v : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,_=>1
  | n+1,i=>v i*degreeAuxStepProduct v n (i+1)

theorem degreeAuxSeed_product_sandwich (T : Finset Offer) (good : ℕ→Graph→Prop)
    (F : Finset Edge) (P : ℕ→DegreeAuxState→Prop) (H : ℕ) (l u : ℕ→ℝ)
    (hL : ∀ i,0≤l i) (hU : ∀ i,0≤u i)
    (hK : ∀ i z,i<H→P i z→(degreeAuxRoster T good i z).Nonempty)
    (hNext : ∀ i z,i<H→P i z→∀ t∈degreeAuxRoster T good i z,P (i+1) (degreeAuxAdvance z t))
    (hBounds : ∀ i z,i<H→P i z→F⊆z.graph.toFinset→
      l i≤degreeAuxSeedStay T good F i z ∧ degreeAuxSeedStay T good F i z≤u i)
    (n i : ℕ) (z : DegreeAuxState) (hTime : i+n≤H) (hz : P i z) (hF : F⊆z.graph.toFinset) :
    degreeAuxStepProduct l n i≤degreeAuxMean T good (degreeAuxSeedPay F) n i z ∧
      degreeAuxMean T good (degreeAuxSeedPay F) n i z≤degreeAuxStepProduct u n i := by
  have hProd (v : ℕ→ℝ) (hV : ∀ i,0≤v i) (k j : ℕ) : 0≤degreeAuxStepProduct v k j := by
    induction k generalizing j with
    | zero => exact zero_le_one
    | succ k ih => exact mul_nonneg (hV j) (ih (j+1))
  induction n generalizing i z with
  | zero => simp [degreeAuxStepProduct,degreeAuxMean,degreeAuxSeedPay,hF]
  | succ n ih =>
    have hi : i<H := by omega
    let A := degreeAuxRoster T good i z
    let K := A.filter (fun t=>F⊆(degreeAuxAdvance z t).graph.toFinset)
    let c (t : DegreeAuxMove) :=
      degreeAuxMean T good (degreeAuxSeedPay F) n (i+1) (degreeAuxAdvance z t)
    let qL := degreeAuxStepProduct l n (i+1)
    let qU := degreeAuxStepProduct u n (i+1)
    have hA : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr (hK i z hi hz)
    have hS : (∑ t∈A,c t)=∑ t∈K,c t := by
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases h : F⊆(degreeAuxAdvance z t).graph.toFinset
      · simp [h]
      · simp only [ite_eq_right h]
        exact degreeAuxSeed_failed T good F _ _ _ h
    have hB (t : DegreeAuxMove) (ht : t∈K) : qL≤c t ∧ c t≤qU := by
      obtain ⟨ht,htF⟩ := mem_filter.mp ht
      exact ih (i+1) _ (by omega) (hNext i z hi hz t ht) htF
    have hLo : (K.card:ℝ)*qL≤∑ t∈K,c t := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun t ht=>(hB t ht).1)
    have hHi : ∑ t∈K,c t≤(K.card:ℝ)*qU := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun t ht=>(hB t ht).2)
    obtain ⟨hL0,hU0⟩ := hBounds i z hi hz hF
    change l i≤(K.card:ℝ)/A.card at hL0
    change (K.card:ℝ)/A.card≤u i at hU0
    change l i*qL≤(∑ t∈A,c t)/A.card ∧ (∑ t∈A,c t)/A.card≤u i*qU
    rw [hS]
    constructor
    · exact (mul_le_mul_of_nonneg_right hL0 (hProd l hL _ _)).trans
        ((by ring : (K.card:ℝ)/A.card*qL=((K.card:ℝ)*qL)/A.card).le.trans
          (div_le_div_of_nonneg_right hLo hA.le))
    · exact (div_le_div_of_nonneg_right hHi hA.le).trans
        ((by ring : ((K.card:ℝ)*qU)/A.card=(K.card:ℝ)/A.card*qU).le.trans
          (mul_le_mul_of_nonneg_right hU0 (hProd u hU _ _)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
