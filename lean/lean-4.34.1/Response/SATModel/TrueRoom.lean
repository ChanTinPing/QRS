module

public import Response.SATModel.Aggregate
public import Response.SATModel.Room72
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open SATSign (orbitLimits orbitScale)

theorem span_pos (k : ℕ) : 0 < span k := by unfold span Q sampleMass;positivity

theorem accurate_room (k : ℕ) (hk : k < 2048) :
    Below (moment (updateLaw surrogate) k) ((rawRead k:ℝ)/span k)
      0.00000000000000000001 := by
  have hq : 0 < Q := by decide
  have hcost : (((k%32:ℕ):ℝ)+33*((k/32:ℕ):ℝ))/Q ≤ 0.00000000000000000001 := by
    have h1 : ((k%32:ℕ):ℝ) ≤ 31 := by exact_mod_cast (show k%32 ≤ 31 by omega)
    have h2 : ((k/32:ℕ):ℝ) ≤ 63 := by exact_mod_cast (show k/32 ≤ 63 by omega)
    unfold Q;linarith
  have ht (ij : Slot × Slot) := ((idle.avoid (by decide) hq ij).window32 hq k).weaken hcost
  have ht' (ij : Slot × Slot) : Below (reading id ij ^ k)
      ((splitPower (readNat Q 100 100 ij) k:ℝ)/((Q^part k:ℕ):ℝ))
      0.00000000000000000001 := by
    rw [Nat.cast_pow]
    exact ht ij
  have hm : 0 < (pair small).mass := by rw [pair_small]; decide
  have r := (pair small).aggregate (pow_pos hq _) hm ht'
  rw [pair_small] at r
  rw [←read_update,surrogate,idle.price small small_pos,pair_small]
  exact r

theorem worthy {m j : ℕ} (hm : worth m = true) (hj : j < m) :
    safeRoom (orbitLimits.getD j (0,⟨0,0⟩)) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [worth,Bool.and_eq_true] at hm
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hl
    · exact hm.2
    · exact ih hm.1 hl

theorem safe_of_mem {s : ℕ × SATSign.Box} (hs : s ∈ orbitLimits) : safeRoom s = true := by
  obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp hs
  rw [SATSign.orbitLimits_wellFormed.1] at hi
  have he := worthy tested hi
  rw [List.getD, List.getElem?_eq_getElem (l:=orbitLimits) (i:=i)
    (by rwa [SATSign.orbitLimits_wellFormed.1]),Option.getD_some] at he
  exact h ▸ he

theorem inward {s : ℕ × SATSign.Box} (hs : s ∈ orbitLimits) :
    0 < s.1 ∧ s.1 < 2048 ∧
    (s.2.lo:ℝ) ≤ (orbitScale:ℝ) * ((rawRead s.1:ℝ) / span s.1 - 0.000000033 * √(s.1:ℝ)) ∧
    (orbitScale:ℝ) * ((rawRead s.1:ℝ) / span s.1 + 0.000000033 * √(s.1:ℝ)) ≤ (s.2.hi:ℝ) := by
  have h := safe_of_mem hs
  rw [safeRoom,decide_eq_true_eq] at h
  obtain ⟨hp,hk,hg,hw⟩ := h
  have hd : (0:ℝ) < span s.1 := by exact_mod_cast span_pos _
  have hz : (0:ℝ) < orbitScale := by exact_mod_cast (show 0 < orbitScale by decide)
  have h0 : (0:ℝ) ≤ gap s := by exact_mod_cast hg
  have hh : ((33:ℝ)*orbitScale*span s.1)^2*(s.1:ℝ) ≤ (10^9*(gap s:ℝ))^2 := by
    exact_mod_cast hw
  have hl : 33*(orbitScale:ℝ)*span s.1 * √(s.1:ℝ) ≤ 10^9 * (gap s:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact hh
  have h₁ : (gap s:ℝ) ≤ (orbitScale:ℝ) * rawRead s.1 - (span s.1:ℝ)*s.2.lo := by
    exact_mod_cast (show gap s ≤ _ from min_le_left _ _)
  have h₂ : (gap s:ℝ) ≤ (span s.1:ℝ)*s.2.hi - (orbitScale:ℝ) * rawRead s.1 := by
    exact_mod_cast (show gap s ≤ _ from min_le_right _ _)
  refine ⟨hp,hk,?_,?_⟩ <;> field_simp <;> linarith only [h₁,h₂,hl]

#print axioms accurate_room
#print axioms inward
end Response.SATModel.Field.Mesh
