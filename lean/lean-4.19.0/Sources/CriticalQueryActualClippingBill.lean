module

public import CriticalQueryTotalClipping
public import CriticalQueryStoppedArrival
@[expose] public section

/-!
# A genuine finite FIFO path supplies the entire active-clip bill
Stopped birth counts need to equal the observed counts only on paths
where the hidden center was not processed. Processed centers are
excluded from their own predictive rate: a separate maximum-degree
bill handles them.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}

theorem true_path_clipping_bill (C : TrueChronology G P S K) (hS : S⊆P) (hK : 0<K)
    (W M : ℕ) (hW : ∀ i ≤ K,(active (C.state i).queue).length≤W)
    (hM : ∀ w∈P,hitsNat G S w≤M) (x0 : V)
    {Z : Type*} (inc : V→List Z→Z→ℕ) (hs : List Z) (tr : Path Z K)
    (hBirth : ∀ w∈P,w∉(C.state K).processed→∀ j : Fin K,
      (hostHits G w (C.births j.val)).card=birthsOnPath (inc w) K hs tr j) :
    (∑ i∈C.popIndices,(C.clippedOvercount x0 i:ℝ)) ≤
       (((K*(M*(M+2*M^2))):ℕ):ℝ) + 27*(∑ w∈P, ∑ u∈orderedNearTimes K W,
        timedChooseProduct (inc w) (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs tr) := by
  have hA := (Nat.cast_le (α:=ℝ)).2 (C.total_clipping_charge hS x0 M hM)
  push_cast at hA
  have hB (w : V) (hw : w∈P.filter (fun w=>w∉(C.state K).processed)) :
      ((C.centerCertificates w).card:ℝ) ≤ 27*(∑ u∈orderedNearTimes K W,
          timedChooseProduct (inc w) (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs tr) := by
    apply real_certificate_count_le K W (hostHits G w (knownRetained (C.state K)))
      (C.birthColor hK) (C.centerCertificates w) (C.all_certificates_physical hS w)
      (C.all_certificates_close hS hK W hW w) (inc w) hs tr
    intro j
    rw [C.birthColorClass hS hK]
    exact hBirth w (mem_filter.mp hw).1 (mem_filter.mp hw).2 j
  have hSub : (∑ w∈P.filter (fun w=>w∉(C.state K).processed), ∑ u∈orderedNearTimes K W,
    timedChooseProduct (inc w) (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs tr)≤
      ∑ w∈P,∑ u∈orderedNearTimes K W,
        timedChooseProduct (inc w) (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs tr :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w h1 h2 =>
      sum_nonneg fun u _=>timedChooseProduct_nonneg _ _ _ _ _ _
  have hSum := sum_le_sum hB
  rw [←mul_sum] at hSum
  push_cast
  exact hA.trans (add_le_add_right (hSum.trans (mul_le_mul_of_nonneg_left hSub (by norm_num))) _)

end
end JSP960.CriticalQuery.FixedSample.TrueChronology

namespace JSP960.CriticalQuery.FixedSample
noncomputable section
/-- Normalized critical scale: n≈R^6, K≈R², W≈R and q≈R^-3. -/
theorem active_clip_polynomial_scale (R N K W M B q a k0 w0 p0 q0 a0 : ℝ)
    (hR : 0<R) (hN : 0≤N) (hK : 0≤K) (hW : 0≤W+1) (hM : 0≤M)
    (ha : 0≤a) (hw0 : 0≤w0)
    (hp0 : 0≤p0) (hq0 : 0≤q0)
    (hN' : N≤p0*R^6) (hK' : K≤k0*R^2) (hW' : W+1≤w0*R)
    (hq' : q≤q0/R^3) (ha' : a≤a0*B/R^3) :
    q*(K*(M*(M+2*M^2)))+q*27*N*(2*K^2*(W+1))*a^3 ≤
      q0*k0*(M^2+2*M^3)/R+54*q0*p0*k0^2*w0*a0^3*B^3/R := by
  have h1 : q*(K*(M*(M+2*M^2))) ≤ (q0/R^3)*((k0*R^2)*(M*(M+2*M^2))) := by gcongr
  have h2 : q*27*N*(2*K^2*(W+1))*a^3 ≤
      (q0/R^3)*27*(p0*R^6)*(2*(k0*R^2)^2*(w0*R))*(a0*B/R^3)^3 := by gcongr
  apply (add_le_add h1 h2).trans_eq
  field_simp [hR.ne']
  ring

#print axioms TrueChronology.true_path_clipping_bill
#print axioms active_clip_polynomial_scale
end
end JSP960.CriticalQuery.FixedSample
