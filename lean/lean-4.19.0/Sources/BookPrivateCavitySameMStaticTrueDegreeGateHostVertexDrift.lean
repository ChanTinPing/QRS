module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostVertexInventory
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDivideL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The sum of conditional edge-predictor drifts incident with a vertex
inherits the physical signed × annealed absolute estimate, with one
factor equal to the actual maximum prefix degree. -/
theorem degree_gate_vertex_signed_absolute_divided_L2 (T : Finset Offer) (good : ℕ→Graph→Prop)
    (i N : ℕ) (G₀ : Graph) (F : Graph→Edge→ℝ) (X : Graph→Finset Edge)
    (P Q L D : ℝ)
    (hSigned : ∀ G,good i G→∀ e∈X G,|F G e|≤P)
    (hAbsolute : guardedHostMean T good (fun G=>∑ e∈X G,|F G e|) i 0 G₀≤Q)
    (hP : 0≤P) (hL : 0<L) (hD : 0≤D)
    (hFloor : ∀ G,good i G→L≤((liveProposals T G).card:ℝ))
    (hCap : ∀ G,good i G→∀ v : Fin N,((degreeGateVertexInventory (X G) v.val).card:ℝ)≤D) :
    guardedHostMean T good (fun G=>∑ v : Fin N,
      (∑ e∈degreeGateVertexInventory (X G) v.val,F G e/((liveProposals T G).card:ℝ))^2) i 0 G₀≤
      2*D*(P*Q/L^2) := by
  let f (G : Graph) (e : Edge) := F G e/((liveProposals T G).card:ℝ)
  have hPoint (G : Graph) (hG : good i G) :
      (∑ v : Fin N,(∑ e∈degreeGateVertexInventory (X G) v.val,f G e)^2)≤
        (2*D)*(∑ e∈X G,(f G e)^2) := by
    have hRows (v : Fin N) : (∑ e∈degreeGateVertexInventory (X G) v.val,f G e)^2≤
        D*(∑ e∈degreeGateVertexInventory (X G) v.val,(f G e)^2) := by
      have H := sum_mul_sq_le_sq_mul_sq (degreeGateVertexInventory (X G) v.val) (fun _=>(1:ℝ)) (f G)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at H
      exact H.trans (mul_le_mul_of_nonneg_right (hCap G hG v) (sum_nonneg fun _ _=>sq_nonneg _))
    have hCard (e : Edge) : (∑ v : Fin N,if e.1=v.val ∨ e.2=v.val then (1:ℝ) else 0)≤2 := by
      let I : Finset (Fin N) := univ.filter (fun v : Fin N=>e.1=v.val ∨ e.2=v.val)
      have hSub : I.image Fin.val⊆{e.1,e.2} := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        simpa only [mem_insert,mem_singleton,eq_comm] using (mem_filter.mp hv).2
      have hCd : I.card≤2 := by
        rw [←card_image_of_injective I Fin.val_injective]
        exact (card_le_card hSub).trans ((card_insert_le (a:=e.1) (s:={e.2})).trans (by simp))
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hCd
    have hTotals : (∑ v : Fin N,∑ e∈degreeGateVertexInventory (X G) v.val,(f G e)^2)≤2*(∑ e∈X G,(f G e)^2) := by
      unfold degreeGateVertexInventory
      simp_rw [sum_filter]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro e _
      have hEq (v : Fin N) : (if e.1=v.val ∨ e.2=v.val then (f G e)^2 else 0)=
        (if e.1=v.val ∨ e.2=v.val then (1:ℝ) else 0)*(f G e)^2 := by split_ifs <;> simp
      simp_rw [hEq]
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hCard e) (sq_nonneg _)
    refine (sum_le_sum (fun v _=>hRows v)).trans ?_
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hTotals hD).trans_eq (by ring)
  have hOrig := degree_gate_signed_absolute_divided_L2 T good i G₀ F X P Q L hSigned hAbsolute hP hL hFloor
  refine (degree_gate_guarded_mean_mono_terminal T good
    (fun G=>∑ v : Fin N,(∑ e∈degreeGateVertexInventory (X G) v.val,f G e)^2)
    (fun G=>(2*D)*(∑ e∈X G,(f G e)^2)) i 0 G₀ (fun G hG=>hPoint G (by simpa using hG))).trans ?_
  rw [guardedHostMean_mul]
  exact mul_le_mul_of_nonneg_left hOrig (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
