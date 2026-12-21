module

public import TerminalDegreeLateEnergyRawC4TwoEdgeCounts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery.FixedSample
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact observed-density raw-to-signed identity on the actual finite
triangle-free graph; no stochastic model or moment hypotheses. -/
theorem triangleFree_signedC4_from_raw_observed (A : V→V→Bool)
    (h0 : ∀ a,A a a=false) (hS : ∀ a b,A a b=A b a)
    (hTF : ∀ a b c,a≠b→a≠c→b≠c→A a b=true→A b c=true→A a c=false)
    (hN : 3≤Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    let p := observedDensity A
    let d := observedDegree A
    let f := fun v=>d v-(n-1)*p
    let U := ∑ a,(f a)^2
    let x := c4Adj01 A
    let R := ∑ a,∑ b,x a b*f a*f b
    signedC4 (centeredAdjacency A p) =
      signedC4 x-rawC4DensityBaseline n p+(p-(n+3)*p^2/2)*U-p*R/2 := by
  intro n p d f U x R
  let D := (n-1)*p
  have hN' : (3:ℝ)≤n := by dsimp [n]; exact_mod_cast hN
  have hn : 0<n := by linarith
  have hMean := native_observed_degree_mean_eq A (by omega : 2≤Fintype.card V)
  change D=(∑ a,d a)/n at hMean
  have hSum : ∑ a,d a=n*D := by
    have H := (eq_div_iff hn.ne').mp hMean
    linarith only [H]
  have hF : (∑ a,f a)=0 := by
    change (∑ a,(d a-D))=0
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hSum]
    change n*D-n*D=0
    ring
  have hD2 : (∑ a,(d a)^2)=n*D^2+U := by
    calc
      _ = ∑ a,((f a)^2+2*D*f a+D^2) := by
        apply sum_congr rfl
        intro a _
        change (d a)^2=(d a-D)^2+2*D*(d a-D)+D^2
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←mul_sum,hF,mul_zero,add_zero,sum_const,nsmul_eq_mul,card_univ]
        change U+n*D^2=n*D^2+U
        ring
  have hX (a b : V) : x a b=x b a := by unfold x c4Adj01; rw [hS a b]
  have hP : c4Quad (fun a b c d=>x a b*x b c*x c d)=n*D*(D-1)^2+2*(D-1)*U+R := by
    rw [show (c4Quad (fun a b c d=>x a b*x b c*x c d))=
      ∑ a,∑ b,x a b*(d a-1)*(d b-1) from raw_triangleFree_3path_degree_product A h0 hS hTF]
    exact raw_degree_product_exact x hX d (raw_adj_at_observed_degree A) D hF
  have hW : c4Quad (fun a b c _=>x a b*x b c)=(n-3)*(n*D^2+U-n*D) := by
    change c4Quad (fun a b c _=>c4Adj01 A a b*c4Adj01 A b c)=_
    rw [raw_c4_adjacent_edge_sector A h0 hS,Nat.cast_sub hN]
    change (n-3)*((∑ a,(d a)^2)-∑ a,d a)=_
    rw [hD2,hSum]
  have hB : c4Quad (fun a b c d=>x a b*x c d)=(n*D)^2-4*(n*D^2+U)+2*n*D := by
    change c4Quad (fun a b c d=>c4Adj01 A a b*c4Adj01 A c d)=_
    rw [raw_c4_opposite_edge_sector A h0 hS]
    change (∑ a,d a)^2-4*(∑ a,(d a)^2)+2*(∑ a,d a)=_
    rw [hD2,hSum]
    ring
  have hE : c4Quad (fun a b _ _=>x a b)=(n-2)*(n-3)*n*D := by
    rw [c4Quad_const_last_two (n:=Fintype.card V) rfl,Nat.cast_sub hN,
      Nat.cast_sub (show 2≤Fintype.card V by omega)]
    have hRow (a : V) : (∑ b∈univ.erase a,x a b)=d a := raw_adj_sum_erase a (h0 a)
    simp_rw [hRow,hSum]
    change (n-3)*(n-2)*(n*D)=(n-2)*(n-3)*n*D
    ring
  exact C4_raw_centered_from_motif_counts A p U R hP hW hB hE (c4Quad_empty_count hN)

#print axioms triangleFree_signedC4_from_raw_observed
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
