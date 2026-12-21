module

public import TerminalDegreeLateEnergyRawC4Physical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {R E T : Type*} [DecidableEq E]

def rawTriangleAtEdge (C : Finset T) (edges : T→Finset E) (e : E) : ℕ :=
  (C.filter (fun t=>e∈edges t)).card

theorem raw_incidence_weighted (C : Finset T) (edges : T→Finset E) (G : Finset E)
    (h : ∀ t∈C,edges t⊆G) (f : E→ℝ) :
    (∑ t∈C,∑ e∈edges t,f e)=∑ e∈G,(rawTriangleAtEdge C edges e:ℝ)*f e := by
  symm
  have H (e : E) : (rawTriangleAtEdge C edges e:ℝ)*f e =
      ∑ t∈C,if e∈edges t then f e else 0 := by
    unfold rawTriangleAtEdge
    rw [sum_ite,sum_const,sum_const_zero,nsmul_eq_mul,add_zero]
  simp_rw [H]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [sum_ite,sum_const_zero,add_zero]
  have hEq : G.filter (fun e=>e∈edges t)=edges t := by
    ext e
    exact mem_filter.trans ⟨And.right,fun he=>⟨h t ht he,he⟩⟩
  rw [hEq]

theorem raw_incidence_sum (C : Finset T) (G : Finset E) (edges : T→Finset E)
    (h : ∀ t∈C,edges t⊆G) :
    (∑ e∈G,(rawTriangleAtEdge C edges e:ℝ))=∑ t∈C,((edges t).card:ℝ) := by
  simpa [nsmul_eq_mul] using (raw_incidence_weighted C edges G h (fun _=> (1:ℝ))).symm

/-- Exact accepted-index raw ring drift with the single-density part
removed. Each element of the cycle roster contributes once. -/
theorem raw_rim_generator_centered_covariance (C : Finset T) (edges : T→Finset E)
    (R₀ : Finset R) (rim : R→Finset E) (G : Finset E)
    (hC : C.Nonempty) (hG : G.Nonempty)
    (hSizeT : ∀ t∈C,(edges t).card=3) (hTG : ∀ t∈C,edges t⊆G)
    (hSizeR : ∀ r∈R₀,(rim r).card=4)
    (hTwo : ∀ t∈C,∀ r∈rawRimRoster R₀ rim G,(edges t∩rim r).card≤2) :
    let m := (G.card:ℝ)
    let Q := (C.card:ℝ)
    let Z := ((rawRimRoster R₀ rim G).card:ℝ)
    let δ (e : E) := (rawTriangleAtEdge C edges e:ℝ)-3*Q/m
    let ψ (e : E) := (rawRimAtEdge R₀ rim G e:ℝ)-4*Z/m
    (∑ t∈C,(Z-((rawRimRoster R₀ rim (G\edges t)).card:ℝ)))/Q =
      12*Z/m+((∑ e∈G,δ e*ψ e)-∑ t∈C,(rawRimDoubleHit R₀ rim G (edges t):ℝ))/Q := by
  intro m Q Z δ ψ
  let F (e : E) := (rawTriangleAtEdge C edges e:ℝ)
  let P (e : E) := (rawRimAtEdge R₀ rim G e:ℝ)
  have hC0 : 0<Q := by dsimp [Q]; exact_mod_cast card_pos.mpr hC
  have hG0 : 0<m := by dsimp [m]; exact_mod_cast card_pos.mpr hG
  have hF : (∑ e∈G,F e)=3*Q := by
    dsimp [F]
    rw [raw_incidence_sum C G edges hTG]
    have hW : ∀ t∈C,((edges t).card:ℝ)=3 := by
      intro t ht
      rw [hSizeT t ht]
      norm_num
    rw [sum_congr rfl hW]
    simp [nsmul_eq_mul,mul_comm,Q]
  have hP : (∑ e∈G,P e)=4*Z := by
    change (∑ e∈G,(rawTriangleAtEdge (rawRimRoster R₀ rim G) rim e:ℝ))=_
    rw [raw_incidence_sum (rawRimRoster R₀ rim G) G rim
      (fun r hr=>(mem_filter.mp hr).2)]
    have hW : ∀ r∈rawRimRoster R₀ rim G,((rim r).card:ℝ)=4 := by
      intro r hr
      rw [hSizeR r (mem_filter.mp hr).1]
      norm_num
    rw [sum_congr rfl hW]
    simp [nsmul_eq_mul,mul_comm,Z]
  have hSum :
      (∑ e∈G,F e*P e)=12*Q*Z/m+∑ e∈G,δ e*ψ e := by
    have hExp : ∀ e,δ e*ψ e=F e*P e-(3*Q/m)*P e-(4*Z/m)*F e+(3*Q/m)*(4*Z/m) := by
      intro e
      dsimp [δ,ψ,F,P]
      ring
    simp_rw [hExp,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hF,hP]
    change _=12*Q*Z/m+(_-(3*Q/m)*(4*Z)-(4*Z/m)*(3*Q)+(3*Q/m)*(m*(4*Z/m)))
    field_simp
    ring
  rw [raw_rim_uniform_deletion_generator C edges R₀ rim G hTwo,
    raw_incidence_weighted C edges G hTG P,hSum]
  field_simp
  ring

#print axioms raw_rim_generator_centered_covariance
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
