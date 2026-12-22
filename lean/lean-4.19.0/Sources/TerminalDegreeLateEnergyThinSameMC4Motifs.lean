module

public import TerminalDegreeLateEnergyThinSameMAnyGapLaw
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def c4Quad (f : V→V→V→V→ℝ) : ℝ :=
  ∑ a,∑ b,∑ c,∑ d,if distinctCycle a b c d then f a b c d else 0

def c4Adj01 (A : V→V→Bool) (a b : V) : ℝ := if A a b then 1 else 0

theorem c4Quad_rotate (f : V→V→V→V→ℝ) :
    c4Quad (fun a b c d=>f b c d a)=c4Quad f := by
  unfold c4Quad
  have h (a b c d : V) : distinctCycle a b c d ↔ distinctCycle b c d a := by
    unfold distinctCycle
    constructor
    · rintro ⟨hab,hac,had,hbc,hbd,hcd⟩
      exact ⟨hbc,hbd,hab.symm,hcd,hac.symm,had.symm⟩
    · rintro ⟨hbc,hbd,hba,hcd,hca,hda⟩
      exact ⟨hba.symm,hca.symm,hda.symm,hbc,hbd,hcd⟩
  calc
    _=(∑ a,∑ b,∑ c,∑ d,if distinctCycle b c d a then f b c d a else 0) := by
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      apply sum_congr rfl; intro c _
      apply sum_congr rfl; intro d _
      by_cases H : distinctCycle a b c d
      · simp only [ite_eq_left H,ite_eq_left ((h a b c d).mp H)]
      · simp only [ite_eq_right H,ite_eq_right (fun HH=>H ((h a b c d).mpr HH))]
    _=_ := c4_quad_sum_rotate (fun a b c d=>if distinctCycle a b c d then f a b c d else 0)

theorem c4Quad_add (f g : V→V→V→V→ℝ) :
    c4Quad (fun a b c d=>f a b c d+g a b c d) = c4Quad f+c4Quad g := by
  unfold c4Quad
  simp only [←sum_add_distrib]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  by_cases h : distinctCycle a b c d <;> simp [h]

theorem c4Quad_mul (q : ℝ) (f : V→V→V→V→ℝ) :
    c4Quad (fun a b c d=>q*f a b c d)=q*c4Quad f := by
  unfold c4Quad
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  by_cases h : distinctCycle a b c d <;> simp [h]

/-- Exact decomposition into the unsigned ring, an open simple 3-path, the
two adjacent/opposite two-edge sectors, one edge, and the empty sector.
Each coefficient is a positive finite pattern count, which may be taken
under the original suffix law; the alternating signs precede normalization. -/
theorem signedC4_exact_motif_polynomial (A : V→V→Bool) (p : ℝ) :
    let x := c4Adj01 A
    8*signedC4 (centeredAdjacency A p) =
      c4Quad (fun a b c d=>x a b*x b c*x c d*x d a) -
      4*p*c4Quad (fun a b c d=>x a b*x b c*x c d) +
      p^2*(4*c4Quad (fun a b c _=>x a b*x b c)+
        2*c4Quad (fun a b c d=>x a b*x c d)) -
      4*p^3*c4Quad (fun a b _ _=>x a b)+p^4*c4Quad (fun _ _ _ _ : V=>1) := by
  intro x
  have hC4 : 8*signedC4 (centeredAdjacency A p)=
      c4Quad (fun a b c d=>(x a b-p)*(x b c-p)*(x c d-p)*(x d a-p)) := by
    unfold signedC4 c4Quad
    rw [show ∀ z : ℝ,8*(z/8)=z by intro z; ring]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro d _
    by_cases h : distinctCycle a b c d
    · have h' := h
      unfold distinctCycle at h'
      simp only [h,ite_true,cycleWeight,centeredAdjacency,ite_eq_right h'.1,ite_eq_right h'.2.2.2.1,
        ite_eq_right h'.2.2.2.2.2,ite_eq_right h'.2.2.1.symm]
      rfl
    · simp [h]
  rw [hC4]
  let four (a b c d : V) := x a b*x b c*x c d*x d a
  let path (a b c d : V) := x a b*x b c*x c d
  let wedge (a b c d : V) := x a b*x b c
  let pair (a b c d : V) := x a b*x c d
  let single (a b c d : V) := x a b
  have he (a b c d : V) :
      (x a b-p)*(x b c-p)*(x c d-p)*(x d a-p) =
        four a b c d+
          (-p)*(path a b c d+path b c d a+path c d a b+path d a b c)+
          p^2*(wedge a b c d+wedge b c d a+wedge c d a b+wedge d a b c+pair a b c d+pair b c d a)+
          (-(p^3))*(single a b c d+single b c d a+single c d a b+single d a b c)+p^4*1 := by
    dsimp [four,path,wedge,pair,single]
    ring
  simp only [he,c4Quad_add,c4Quad_mul]
  have rot (f : V→V→V→V→ℝ) :
      c4Quad (fun a b c d=>f b c d a)=c4Quad f ∧
      c4Quad (fun a b c d=>f c d a b)=c4Quad f ∧
      c4Quad (fun a b c d=>f d a b c)=c4Quad f := by
    have h1 := c4Quad_rotate f
    have h2 := c4Quad_rotate (fun a b c d=>f b c d a)
    have h3 := c4Quad_rotate (fun a b c d=>f c d a b)
    exact ⟨h1,h2.trans h1,h3.trans (h2.trans h1)⟩
  rw [(rot path).1,(rot path).2.1,(rot path).2.2,
    (rot wedge).1,(rot wedge).2.1,(rot wedge).2.2,(rot pair).1,
    (rot single).1,(rot single).2.1,(rot single).2.2]
  dsimp only [four,path,wedge,pair,single]
  ring

#print axioms signedC4_exact_motif_polynomial
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
