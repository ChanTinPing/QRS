module

public import TrueFourCycleNonincidentActualCarrier
public import TrueFourCycleNonincidentCodeSupportCap
public import TrueFourCycleNonincidentFixedOffRosterMass
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity
open JSP960.BookJointSurvival MeasureTheory Set
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Actual experiment indexed by the original prefix outcomes. The flagged
alternative is empty if no physical host realizes the fixed pivot/target.
The good predicate is not used to renormalize the law. -/
theorem actual_nonincident_prefix_three_case_budget
    {H I : Type*} [Fintype I] (Q : OutcomeLaw H)
    (off : I) (z : Offer) (seed : Finset Edge) (y n B k : ℕ)
    (host : H→Graph) (good : H→Bool)
    (cfg : ∀ h,Option (NativeNonincidentCase I off z (host h) seed y n))
    (s : ℝ) (hs : s≤2)
    (p C θ R O : ℝ) (hp : 0≤p) (hp₁ : p≤1) (hC : 1≤C) (hθ : 0≤θ)
    (hDensity : 1≤(n:ℝ)*p^2) :
    let X := ClockWithout off→ℝ
    let ν : Measure X := PriorityClockLaw.clockMeasure clockMeasure
    let bad (h : H) : Set X := {x | good h=true ∧ ∃ K,cfg h=some K ∧
      nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}
    let raw (h : H) : Set X := {x | good h=true ∧ ∃ K,cfg h=some K ∧
      ¬nativeTerminalClockGate k (K.localTape x)}
    let high (h : H) : Set X := {x | good h=true ∧ ∃ K,cfg h=some K ∧
      nativeTerminalClockGate k (K.localTape x) ∧
      40≤nativeTerminalFourExtra K.init K.label K.pivot B k K.e K.f (K.localTape x)}
    let seen := (faceVerts z∪{y}).toList
    mixedClockMass Q (fun _=>ν) raw≤R →
    mixedClockMass Q (fun _=>ν) high≤O →
    (∀ ℓ b,ℓ≤k → b≤80 → b≤ℓ → ∀ c : NonincidentPaidCode n ℓ b 1520,
      prob Q (fun h=>good h && decide
        (nonincidentCanonicalSupport seed z seen c⊆(host h).toFinset))≤
          p^(nonincidentCanonicalSupport seed z seen c).card) →
    (∀ ℓ b,ℓ≤k → b≤80 → b≤ℓ → ∀ c : NonincidentPaidCode n ℓ b 1520,
      ∀ h∈Q.outcomes,∀ K,cfg h=some K →
      (ν {x | K.localTape x∈nonincidentCanonicalFiber K.init K.label K.pivot B k 38 seen c}).toReal≤
        C^c.2.val.card*θ^ℓ/(ℓ.factorial:ℝ)) →
    mixedClockMass Q (fun _=>ν) bad≤ R+O+
      81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
        p^(seed.card+1)*C^1520*Real.exp (3*((n:ℝ)*p^2)*θ) := by
  classical
  intro X ν bad raw high seen hRaw hHigh hSpread hPaid
  let F (ℓ b : ℕ) (c : NonincidentPaidCode n ℓ b 1520) (h : H) : Set X :=
    match cfg h with
    | none => ∅
    | some K => {x | K.localTape x∈nonincidentCanonicalFiber K.init K.label K.pivot B k 38 seen c}
  let shape (j : Fin (k+1)×Fin 81) (h : H) : Set X :=
    if j.2.val≤j.1.val then
      {x | ∃ c : NonincidentPaidCode n j.1.val j.2.val 1520,x∈F _ _ c h ∧
        good h=true ∧ nonincidentCanonicalSupport seed z seen c⊆(host h).toFinset ∧
        seed.card+2*(j.1.val-j.2.val)+1≤(nonincidentCanonicalSupport seed z seen c).card}
    else ∅
  let M (ℓ b : ℕ) : ℝ := ((((3:ℕ)^ℓ*(ℓ+4)^(2*b)*n^(ℓ-b))*(1521*(ℓ+1)^1520):ℕ):ℝ)
  have hF : IsFiniteMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  apply nonincident_all_native_shapes_budget Q (fun _=>ν) (fun _=>hF) bad raw high k n seed.card
    shape M p C θ R O hp (zero_le_one.trans hC) hθ hDensity ?_ hRaw hHigh ?_ ?_ ?_
  · intro h hh x hx
    obtain ⟨hg,K,hK,hDis⟩ := hx
    rcases native_nonincident_case_cover K B k s hs x hDis with hR|hO|⟨ℓ,b,hL,hB,hBL,c,hF',hS,hLo,_⟩
    · exact Or.inl ⟨hg,K,hK,hR⟩
    · by_cases hG : nativeTerminalClockGate k (K.localTape x)
      · exact Or.inr (Or.inl ⟨hg,K,hK,hG,hO⟩)
      · exact Or.inl ⟨hg,K,hK,hG⟩
    · let j : Fin (k+1)×Fin 81 := (⟨ℓ,by omega⟩,⟨b,by omega⟩)
      apply Or.inr
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨j,?_⟩
      have hFC : x∈F ℓ b c h := by simpa only [F,hK] using! hF'
      change x∈shape j h
      unfold shape
      rw [ite_eq_left (show j.2.val≤j.1.val from hBL)]
      exact ⟨c,hFC,hg,hS,hLo⟩
  · intro j hj h
    simp [shape,not_le_of_gt hj]
  · intro j hj
    have hL : j.1.val≤k := by omega
    have hB : j.2.val≤80 := by omega
    rw [mul_assoc]
    apply nonincident_canonical_fiber_mass Q (fun _=>ν) (fun _=>hF)
      z seen seed n j.1.val j.2.val 1520 host good (shape j) (F _ _) p C θ hp hp₁ hC hθ
      (fun h _ x hx=>by
        change x∈shape j h at hx
        unfold shape at hx
        rw [ite_eq_left hj] at hx
        exact hx) (hSpread _ _ hL hB hj)
    intro c h hh
    cases hK : cfg h with
    | none => simp only [F,hK,measure_empty,ENNReal.toReal_zero]; positivity
    | some K => simpa only [F,hK] using hPaid _ _ hL hB hj c h hh K hK
  · intro ℓ hL b hB hb
    dsimp [M]
    have hc : (ℓ+4:ℝ)≤(k+4:ℝ) := by exact_mod_cast Nat.add_le_add_right hL 4
    have ho : (ℓ+1:ℝ)≤(k+1:ℝ) := by exact_mod_cast Nat.add_le_add_right hL 1
    push_cast
    have hExp : 2*b≤160 := by omega
    have hBase : (1:ℝ)≤(k:ℝ)+4 := by
      linarith [show (0:ℝ)≤(k:ℝ) from Nat.cast_nonneg k]
    have hPow : ((ℓ:ℝ)+4)^(2*b)≤((k:ℝ)+4)^160 :=
      (pow_le_pow_left₀ (by positivity) hc _).trans (pow_le_pow_right₀ hBase hExp)
    have hSkip : ((ℓ:ℝ)+1)^1520≤((k:ℝ)+1)^1520 := pow_le_pow_left₀ (by positivity) ho _
    calc
      _ ≤ 3^ℓ*((k:ℝ)+4)^160*(n:ℝ)^(ℓ-b)*(1521*((k:ℝ)+1)^1520) := by gcongr
      _ = _ := by
        generalize ((k:ℝ)+1)^1520 = u
        generalize ((k:ℝ)+4)^160 = v
        ring

end
end JSP960.TrueFourCycle
