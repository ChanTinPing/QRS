module

public import TrueFourCycleSameMOrdinaryThickGram
public import TrueFourCycleSameMOrdinaryThickGuard
public import TrueFourCyclePrefixSignedGradientPhysicalRows
@[expose] public section

/-! Source-only row and Frobenius ledgers for the actual thick host.
In particular the degree-induced part of off-diagonal B² uses the new
sharp guard, not the weaker production relative-degree guard. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinaryThickAdjacencyGram (n i : ℕ) (G : Graph) : Fin n→Fin n→ℝ :=
  signedCenter (prefixAdjacency G) (sharedBFLp n i)

def ordinaryThickOccupancy (n : ℕ) (G : Graph) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w=>v≠w ∧ canonicalEdge v.val w.val∈G)

theorem ordinary_thick_occupied_kernel_caps (A : V→V→ℝ) (U : V→Finset V)
    (d K D : ℝ) (hD : 0≤D) (hK : 0≤K)
    (hU : ∀ v,((U v).card:ℝ)≤d)
    (hDiag : ∀ i,|signedSquare A i i|≤D)
    (hOff : ∀ i j,i≠j → |signedSquare A i j|≤K) :
    (∀ v i,(∑ j∈U v,|signedSquare A i j|)≤d*K+D) ∧
    (∑ v,∑ i,(signedSquare A i v)^2)≤(Fintype.card V:ℝ)*D^2+(Fintype.card V:ℝ)^2*K^2 := by
  have hBound (i j : V) :
      |signedSquare A i j|≤K+(if i=j then D else 0) := by
    by_cases h : i=j
    · subst j
      simpa only [eq_self,ite_true] using (hDiag i).trans (le_add_of_nonneg_left hK)
    · simpa only [ite_eq_right h,add_zero] using hOff i j h
  constructor
  · intro v i
    have hEq : (∑ j∈U v,if i=j then D else 0)≤D := by
      rw [Finset.sum_ite_eq]
      split <;> simp_all
    have H := sum_le_sum (fun j (_ : j∈U v)=>hBound i j)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_right (hU v) hK) hEq)
  · have hPt (i v : V) : (signedSquare A i v)^2≤K^2+(if i=v then D^2 else 0) := by
      rw [←sq_abs]
      by_cases h : i=v
      · subst v
        simpa only [eq_self,ite_true] using
          (pow_le_pow_left₀ (abs_nonneg _) (hDiag i) 2).trans (le_add_of_nonneg_left (sq_nonneg K))
      · simpa only [ite_eq_right h,add_zero] using pow_le_pow_left₀ (abs_nonneg _) (hOff i v h) 2
    calc
      _ ≤ ∑ v,∑ i, (K^2+(if i=v then D^2 else 0)) :=
        sum_le_sum (fun v _=>sum_le_sum (fun i _=>hPt i v))
      _ = _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Finset.sum_ite_eq',mem_univ,ite_true,card_univ]; ring

theorem ordinary_thick_host_centered_square {n r i : ℕ} {a : ℝ}
    (hn : 12≤n) (G : Graph) (hGood : ordinaryThickGood n r a i G)
    (hLog : 1≤Real.log (n:ℝ)) :
    let p := sharedBFLp n i
    let h := sharedBFLD n i
    let δ := longInjectiveDelta n i
    let K := 384*δ*Real.log (n:ℝ)*h+2*p
    ∀ u v : Fin n,u≠v → |signedSquare (ordinaryThickAdjacencyGram n i G) u v|≤K := by
  intro p h δ K u v huv
  have hIdx : i≤sharedBFLH n := hGood.1.1.1.1.1
  have hp : 0<p := longInjective_density_pos hn hIdx
  have hδ : 0≤δ := by
    have hx : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change 0≤longInjectiveDelta n i
    rw [longInjective_delta_exact hn hIdx, longInjectivePower]
    exact div_nonneg (mul_nonneg longInjective_weight_pos.le (Real.rpow_nonneg hx.le _))
      (mul_nonneg (Real.sqrt_nonneg _) hp.le)
  obtain ⟨hN,_,hLabels⟩ := complete_accepted_geometry hGood.1.1.1.1.2.1
  have hCanon : Canonical G := fun e he=>(hLabels e he).1
  have hVerts (e : Edge) (he : e∈G) : e.2<n := (hLabels e he).2
  obtain ⟨hD,hC⟩ := ordinary_thick_sharp_host n r i a hn G hGood
  let ε := 128*δ*Real.log (n:ℝ)
  have hε : δ≤ε := by
    unfold ε
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hLog),hδ]
  let A : Fin n→Fin n→ℝ := prefixAdjacency G
  have hR (w : Fin n) :
      |(∑ x,A w x)-((Fintype.card (Fin n):ℝ)-1)*p|≤ε*(Fintype.card (Fin n):ℝ)*p := by
    have H := hD w
    simp only [A,prefixAdjacency_row G hN hCanon hVerts w,Fintype.card_fin]
    exact H.trans_eq (by unfold ε p δ; ring)
  have hQ : |signedSquare A u v-(Fintype.card (Fin n):ℝ)*p^2|≤
      ε*(Fintype.card (Fin n):ℝ)*p^2 := by
    simp only [Fintype.card_fin, mul_assoc]
    change |signedSquare A u v-h|≤ε*h
    exact (hC u v huv).trans (mul_le_mul_of_nonneg_right hε (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have hRv : |(∑ x,A x v)-((Fintype.card (Fin n):ℝ)-1)*p|≤ε*(Fintype.card (Fin n):ℝ)*p := by
    have H : (∑ x,A x v)=(∑ x,A v x) :=
      sum_congr rfl (fun x _=>prefixAdjacency_symm G x v)
    rw [H]
    exact hR v
  have hEntry : |A u v|≤1 := by unfold A prefixAdjacency; split <;> norm_num
  have H := signedSquare_centered_offdiag A p huv hp.le hQ (hR u) hRv hEntry
  change |signedSquare (signedCenter A p) u v|≤K
  refine H.trans_eq ?_
  simp only [Fintype.card_fin]
  unfold K ε h sharedBFLD
  ring

#print axioms ordinary_thick_occupied_kernel_caps
#print axioms ordinary_thick_host_centered_square
end
end JSP960.TrueFourCycle
