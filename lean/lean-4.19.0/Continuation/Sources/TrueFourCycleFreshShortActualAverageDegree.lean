module

public import TrueFourCycleFreshShortNativeAllPairDegree
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- Literal native ordered adjacency sums count each sorted edge
twice. No restriction of a Boolean graph to a densely relabelled
subhost is substituted for its physical edge count. -/
theorem off_fresh_actual_adj_double_count
    (N : ℕ) (G : Graph)
    (hOrder : ∀ e∈G.toFinset,e.1<e.2 ∧ e.2<N) :
    (∑ x : Fin N, offFreshAdjRow (prefixAdjacency G) x)=2*(G.toFinset.card:ℝ) := by
  have hA (x y : Fin N) :
      prefixAdjacency G x y =
        ∑ e∈G.toFinset, ((if x.val=e.1 ∧ y.val=e.2 then (1:ℝ) else 0) +
                         (if x.val=e.2 ∧ y.val=e.1 then (1:ℝ) else 0)) := by
    let e := canonicalEdge x.val y.val
    have hPt (f : Edge) (hf : f∈G.toFinset) :
        (if x.val=f.1 ∧ y.val=f.2 then (1:ℝ) else 0) +
          (if x.val=f.2 ∧ y.val=f.1 then (1:ℝ) else 0) = if f=e then 1 else 0 := by
      have hs := (hOrder f hf).1
      have he : edge f.1 f.2=f := by rw [edge_of_le hs.le]
      have hEq : f=e ↔ (x.val=f.1 ∧ y.val=f.2) ∨ (x.val=f.2 ∧ y.val=f.1) := by
        have hh := (edge_eq_iff (x:=x.val) (y:=y.val) (u:=f.1) (v:=f.2))
        change f=edge x.val y.val ↔ _
        rw [eq_comm (a:=f) (b:=edge x.val y.val)]
        simpa only [he] using hh
      by_cases h₁ : x.val=f.1 ∧ y.val=f.2
      · have h₂ : ¬(x.val=f.2 ∧ y.val=f.1) := by
          rintro ⟨h,_⟩
          exact hs.ne (h₁.1.symm.trans h)
        simp only [ite_eq_left h₁,ite_eq_right h₂,ite_eq_left (hEq.mpr (Or.inl h₁)),add_zero]
      · by_cases h₂ : x.val=f.2 ∧ y.val=f.1
        · simp only [ite_eq_right h₁,ite_eq_left h₂,ite_eq_left (hEq.mpr (Or.inr h₂)),zero_add]
        · have h₃ : f≠e := fun h=>(hEq.mp h).elim h₁ h₂
          simp only [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,add_zero]
    rw [Finset.sum_congr rfl hPt]
    by_cases hE : e∈G.toFinset
    · have hNe : x≠y := by
        intro h
        subst y
        have hh := (hOrder e hE).1
        simp [e,canonicalEdge] at hh
      have hG : canonicalEdge x.val y.val∈G := by simpa only [e,List.mem_toFinset] using hE
      simp [prefixAdjacency,hNe,hG,hE]
    · have hG : canonicalEdge x.val y.val∉G := by simpa [e] using hE
      simp [prefixAdjacency,hG,hE]
  unfold offFreshAdjRow
  simp_rw [hA]
  calc
    _ = ∑ x : Fin N,∑ e∈G.toFinset,∑ y : Fin N,
          ((if x.val=e.1 ∧ y.val=e.2 then (1:ℝ) else 0) +
          (if x.val=e.2 ∧ y.val=e.1 then (1:ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = ∑ e∈G.toFinset,∑ x : Fin N,∑ y : Fin N,
          ((if x.val=e.1 ∧ y.val=e.2 then (1:ℝ) else 0) +
          (if x.val=e.2 ∧ y.val=e.1 then (1:ℝ) else 0)) := Finset.sum_comm
    _ = _ := by
      have hC (e : Edge) (he : e∈G.toFinset) :
          (∑ x : Fin N,∑ y : Fin N,
            ((if x.val=e.1 ∧ y.val=e.2 then (1:ℝ) else 0) +
            (if x.val=e.2 ∧ y.val=e.1 then (1:ℝ) else 0)))=2 := by
        have hs := hOrder e he
        let a : Fin N := ⟨e.1,hs.1.trans hs.2⟩
        let b : Fin N := ⟨e.2,hs.2⟩
        have hA (x : Fin N) : x.val=e.1↔x=a := ⟨fun h=>Fin.ext h,fun h=>congrArg (fun i : Fin N=>i.val) h⟩
        have hB (x : Fin N) : x.val=e.2↔x=b := ⟨fun h=>Fin.ext h,fun h=>congrArg (fun i : Fin N=>i.val) h⟩
        simp_rw [hA,hB,ite_and,Finset.sum_add_distrib]
        norm_num
      rw [Finset.sum_congr rfl hC]
      simp [nsmul_eq_mul,mul_comm]

/-- The center of the native moving-degree estimate is exactly
(N−1)p_i with the rounded accepted-step p_i, not the nominal n-scale
center and not the realized terminal density. -/
theorem off_fresh_actual_average_degree_mass
    (N i : ℕ) (G : Graph) (hN : 2≤N) (h : CompleteAcceptedAt N i G) :
    (∑ x : Fin N,offFreshAdjRow (prefixAdjacency G) x)/(N:ℝ) =
      ((N:ℝ)-1)*sharedBFLp N i := by
  obtain ⟨_,hMass,hOrder⟩ := complete_accepted_geometry h
  rw [off_fresh_actual_adj_double_count N G
    (fun e he=>hOrder e (List.mem_toFinset.mp he)),hMass]
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
  unfold sharedBFLp bflNoiseDensity
  rw [Nat.cast_choose_two]
  field_simp [hn.ne',show (N:ℝ)-1≠0 by linarith]

end
end JSP960.TrueFourCycle
