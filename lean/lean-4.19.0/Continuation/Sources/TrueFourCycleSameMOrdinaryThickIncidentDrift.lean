module

public import TrueFourCycleSameMOrdinaryThickEuler
@[expose] public section

/-! Source-only exact conditional linear drift of the true adjacency
four-cycle. The leftover is the occupied codegree fluctuation, before
any Gram or probabilistic bound is introduced. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordinary_thick_differential_scale (A B : V→V→ℝ) (c : ℝ) :
    ordinaryThickDifferential A (fun i j=>c*B i j)=c*ordinaryThickDifferential A B := by
  unfold ordinaryThickDifferential
  rw [show (∑ i,∑ j,signedGradient A i j*(c*B i j))=c*(∑ i,∑ j,signedGradient A i j*B i j) by
    simp only [mul_sum]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring]
  ring

theorem ordinary_thick_differential_add (A B C : V→V→ℝ) :
    ordinaryThickDifferential A (fun i j=>B i j+C i j)=ordinaryThickDifferential A B+ordinaryThickDifferential A C := by
  unfold ordinaryThickDifferential
  simp only [mul_add,sum_add_distrib]

theorem ordinary_thick_differential_mean {U : Type*} (Q : Finset U)
    (B : V→V→ℝ) (E : U→V→V→ℝ) :
    (∑ t∈Q,ordinaryThickDifferential B (E t))/(Q.card:ℝ)=
      ordinaryThickDifferential B (fun i j=>(∑ t∈Q,E t i j)/(Q.card:ℝ)) := by
  have H : (∑ t∈Q,ordinaryThickDifferential B (E t)) =
      ordinaryThickDifferential B (fun i j=>∑ t∈Q,E t i j) := by
    unfold ordinaryThickDifferential
    rw [←mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [←mul_sum]
  rw [H,div_eq_mul_inv]
  have hFn :
      (fun i j=>(∑ t∈Q,E t i j)/(Q.card:ℝ)) =
      fun i j=>(Q.card:ℝ)⁻¹*(∑ t∈Q,E t i j) := by
    funext i j
    rw [div_eq_mul_inv,mul_comm]
  rw [hFn,ordinary_thick_differential_scale,mul_comm]

def ordinaryThickCodegreeCentered (n : ℕ) (T : Finset Offer) (G : Graph) (i j : Fin n) : ℝ :=
  prefixAdjacency G i j*(((trackingWedges T G (canonicalEdge i.val j.val)).card:ℝ)-
    3*((liveProposals T G).card:ℝ)/(G.toFinset.card:ℝ))

def ordinaryThickFlux (n : ℕ) (T : Finset Offer) (G : Graph) (p : ℝ) : ℝ :=
  ordinaryThickDifferential (signedCenter (prefixAdjacency G) p) (ordinaryThickCodegreeCentered n T G)

theorem ordinary_thick_actual_adjacency_linear_drift (n : ℕ) (T : Finset Offer) (G : Graph)
    (hNo : G.Nodup) (hLive : (liveProposals T G).Nonempty)
    (M p : ℝ) (hM : 0<M) (hp : 0<p) (hMass : (G.toFinset.card:ℝ)=M*p) :
    let Q := liveProposals T G
    let B : Fin n→Fin n→ℝ := signedCenter (prefixAdjacency G) p
    let E (t : Offer) (i j : Fin n) :=
      signedCenter (prefixAdjacency (removeOffer G t)) (p-3/M) i j-B i j
    (∑ t∈Q,ordinaryThickDifferential B (E t))/(Q.card:ℝ)=
      -(12/(G.toFinset.card:ℝ))*signedC4 B-ordinaryThickFlux n T G p/(Q.card:ℝ) := by
  intro Q B E
  let m := (G.toFinset.card:ℝ)
  have hm : 0<m := by unfold m; rw [hMass]; positivity
  have hQ : 0<(Q.card:ℝ) := by exact_mod_cast card_pos.mpr hLive
  have hSum (i j : Fin n) :
      ∑ t∈Q,E t i j = (Q.card:ℝ)*(3/M*ordinaryThickOffDiag (Fin n) i j)-
        prefixAdjacency G i j*((trackingWedges T G (canonicalEdge i.val j.val)).card:ℝ) := by
    have hPt (t : Offer) (ht : t∈Q) :
        E t i j=3/M*ordinaryThickOffDiag (Fin n) i j-ordinaryThickDeleted n t i j :=
      ordinary_thick_adjacency_step n G t hNo (mem_filter.mp ht).2 p (3/M) i j
    rw [sum_congr rfl hPt,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [show (∑ t∈Q,ordinaryThickDeleted n t i j)=_ from ordinary_thick_sum_deleted n T G i j]
  have hAvg (i j : Fin n) : (∑ t∈Q,E t i j)/(Q.card:ℝ) =
      (-(3/m))*B i j+(-(1/(Q.card:ℝ)))*ordinaryThickCodegreeCentered n T G i j := by
    rw [hSum]
    unfold B ordinaryThickCodegreeCentered
    by_cases h : i=j
    · subst j
      simp [prefixAdjacency,signedCenter,ordinaryThickOffDiag]
    · simp only [ordinaryThickOffDiag,signedCenter,ite_eq_right h,sub_zero,mul_one]
      let x := prefixAdjacency G i j
      let w := ((trackingWedges T G (canonicalEdge i.val j.val)).card:ℝ)
      let q := (Q.card:ℝ)
      change (q*(3/M)-x*w)/q = -(3/m)*(x-p)+(-(1/q))*(x*(w-3*q/m))
      rw [show m=M*p from hMass]
      field_simp [show q ≠ 0 from hQ.ne',hM.ne',hp.ne']
      ring
  have hDiag (i : Fin n) : B i i=0 := by simp [B,signedCenter,prefixAdjacency]
  have hSym (i j : Fin n) : B i j=B j i := by
    by_cases h : i=j
    · subst j
      rfl
    · simp only [B,signedCenter,ite_eq_right h,ite_eq_right (Ne.symm h),prefixAdjacency_symm G i j]
  rw [ordinary_thick_differential_mean Q B E]
  simp_rw [hAvg]
  rw [ordinary_thick_differential_add,ordinary_thick_differential_scale,ordinary_thick_differential_scale,
    ordinary_thick_Euler B hSym hDiag]
  change -(3/m)*(4*signedC4 B)+ -(1/(Q.card:ℝ))*ordinaryThickFlux n T G p = _
  ring

#print axioms ordinary_thick_differential_mean
#print axioms ordinary_thick_actual_adjacency_linear_drift
end
end JSP960.TrueFourCycle
