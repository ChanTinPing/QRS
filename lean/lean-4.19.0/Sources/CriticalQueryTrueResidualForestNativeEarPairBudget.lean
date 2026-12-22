module

public import CriticalQueryTrueResidualForestNativeEarEncode
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_intersecting_cycle_conditional_ear_budget {G : SimpleGraph V}
    {n M : ℕ} [NeZero n] (e : Fin n↪V) (S : Finset (Finset V)) (q : ℝ) (hq : 0≤q)
    (hCard : ∀ D∈S,3≤D.card∧D.card≤M)
    (hC : ∀ D∈S, ∃ k,k+1≤M ∧ Nonempty (ForestActualEarChart G (k:=k+1) e (fun x=>x∈D)))
    (W : ℝ) (hW : 2*(∑ z : ForestBoundedEar V n (M+1),forestActualEarWeight (forestAdjMatrix G) e q z)≤W)
    (hW₁ : W<1) :
    (∑ D∈S,q^(D\(univ.image e)).card)≤W/(1-W) := by
  classical
  let w := forestActualEarWeight (forestAdjMatrix G) e q (M:=M+1)
  have hNon (z : ForestBoundedEar V n (M+1)) : 0≤w z := by
    unfold w forestActualEarWeight
    split
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg hq _) (forest_open_tape_weight_nonneg (forestAdjMatrix G)
        (fun x y=>by unfold forestAdjMatrix; split <;> positivity) _ _ _ _)
  choose K hK hExist using (fun D : S=>hC D.val D.property)
  let c (D : S) := (hExist D).some
  let f := fun D : S=>q^(D.val\(univ.image e)).card
  have hF := sum_coe_sort S (fun D=>q^(D\(univ.image e)).card)
  rw [←hF]
  change ∑ D : S,f D≤_
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=range M) (g:=K)
    (fun D _=>mem_range.mpr (by have := hK D; omega)) f]
  have hSlot (k : ℕ) : (∑ D∈(univ : Finset S).filter (fun D=>K D=k),f D)≤W^(k+1) := by
    let J := (univ : Finset S).filter (fun D=>K D=k)
    let A (D : S) (h : K D=k) : ForestActualEarChart G (k:=k+1) e (fun x=>x∈D.val) :=
      h ▸ c D
    let a (D : S) (i : Fin (k+1)) : ForestBoundedEar V n (M+1)×Bool :=
      if h : K D=k then
        forestEncodePhysicalEar ((A D h).code i)
          (by have hu := (A D h).outside_len_le_size i; have hv := (hCard D.val D.property).2; omega)
      else
        ((0,0,⟨0,fun _=>e 0⟩),true)
    have hf : ∀ D∈J,f D=∏ i,w (a D i).1 := by
      intro D hD
      have h := (mem_filter.mp hD).2
      have he (i : Fin (k+1)) : w (a D i).1=q^((A D h).code i).outside.length := by
        unfold a w
        rw [dite_eq_left h]
        exact forest_real_ear_domain_weight_exact (A D h) (hCard D.val D.property).1 i _ q
      simp_rw [he]
      exact (A D h).exact_external_mass q
    have hI : Set.InjOn a (↑J:Set S) := by
      intro x hx y hy eXY
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      have hh : (A x h1).code=(A y h2).code := by
        funext i
        have H := congrArg (fun z=>forestDecodePhysicalEar (z i)) eXY
        dsimp only [a] at H
        simpa only [dite_eq_left h1,dite_eq_left h2,forest_decode_encode_physical_ear] using H
      have hSet := ForestActualEarChart.code_injective G e _ _ (A x h1) (A y h2) hh
      apply Subtype.ext
      ext z
      exact iff_of_eq (congrFun hSet z)
    exact (forest_injective_ear_weight_budget w hNon (k+1) J a hI f hf).trans
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (sum_nonneg (fun z _=>hNon z))) hW _)
  have hW0 : 0≤W := (mul_nonneg (by norm_num) (sum_nonneg (fun z _=>hNon z))).trans hW
  refine (sum_le_sum (fun k _=>hSlot k)).trans ?_
  simp_rw [pow_succ',←mul_sum]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
    (forest_cycle_geometric_sum W hW0 hW₁ M) hW0

#print axioms forest_intersecting_cycle_conditional_ear_budget
end
end JSP960.CriticalQuery.FixedSample
