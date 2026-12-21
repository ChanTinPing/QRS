module

public import CriticalQueryTrueResidualForestChordRepresentativeMaps
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V W : Type*} [Fintype I] [DecidableEq I] [Fintype V]
  [DecidableEq V] [DecidableEq W]

/-- Sum all defective physical witness probabilities by a finite
representative pattern. The number of encodings depends only on the
fixed number of slots, not on the graph size. -/
theorem forest_chord_defective_family_sum (A : V→Finset V) (L B : ℕ)
    (hB₀ : 1≤B) (hBall : ∀ v,(forestStepBall A v L).card≤B)
    (S : Finset W) (code : W→I→V) (hInj : Set.InjOn code (↑S : Set W))
    (mass : W→ℝ) (ρ u : ℝ) (hρ : 0≤ρ) (hu : 0≤u)
    (hK : 1≤(Fintype.card V:ℝ)) (hSmall : (Fintype.card V:ℝ)^2*u≤1)
    (hPattern : ∀ w∈S,∃ r : I→I,∃ s : ℕ,
      (∀ j,code w j∈forestStepBall A (code w (r j)) L) ∧
      ((univ : Finset I).image r).card+1≤2*s ∧ mass w≤ρ*u^s) :
    ∑ w∈S,mass w ≤ (Fintype.card (I→I):ℝ)*
      (ρ*(B:ℝ)^(Fintype.card I)*((Fintype.card V:ℝ)*u)) := by
  classical
  choose repr s hBall' hDef hMass using hPattern
  let pat := fun w=>if hw : w∈S then repr w hw else id
  let k := (Fintype.card V:ℝ)
  have hu' : u≤1 := (show u≤k^2*u by
    have h2 : 1≤k^2 := one_le_pow₀ hK
    have hh := mul_le_mul_of_nonneg_right h2 hu
    rwa [one_mul] at hh).trans hSmall
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=(univ : Finset (I→I))) (g:=pat)
    (fun _ _=>mem_univ _) mass]
  calc
    _ ≤ ∑ _r : I→I,ρ*(B:ℝ)^(Fintype.card I)*(k*u) := by
      apply sum_le_sum
      intro r _
      let S' := S.filter (fun w=>pat w=r)
      let q := ((univ : Finset I).image r).card
      let v := (q+2)/2
      have hDef' : q+1≤2*v := by unfold v; omega
      have hAll : ∀ w∈S',∀ j,code w j∈forestStepBall A (code w (r j)) L := by
        intro w hw j
        obtain ⟨hwS,he⟩:=mem_filter.mp hw
        have hr : r = pat w := he.symm
        rw [hr]
        simpa [pat,hwS] using hBall' w hwS j
      have hC := forest_chord_witness_family_pattern_card A L B hBall S' code r
        (fun _ hw _ hv=>hInj (mem_filter.mp hw).1 (mem_filter.mp hv).1) hAll
      have hC' : (S'.card:ℝ)≤k^q*(B:ℝ)^(Fintype.card I-q) := by
        dsimp only [k,q]
        exact_mod_cast hC
      have hM : ∀ w∈S',mass w≤ρ*u^v := by
        intro w hw
        obtain ⟨hwS,he⟩:=mem_filter.mp hw
        have hd : q+1≤2*s w hwS := by
          have hh : r = repr w hwS := he.symm.trans (by simp [pat,hwS])
          simpa [q,hh] using hDef w hwS
        have hv : v≤s w hwS := by unfold v; omega
        obtain ⟨r',hr'⟩:=Nat.exists_eq_add_of_le hv
        have hu'' : u^(s w hwS)≤u^v := by
          rw [hr',pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hu _) (pow_le_one₀ hu hu')
        exact (hMass w hwS).trans (mul_le_mul_of_nonneg_left hu'' hρ)
      have hNum := forest_chord_pattern_power k u q v hK hu hSmall hDef'
      have hBP : (B:ℝ)^(Fintype.card I-q)≤(B:ℝ)^(Fintype.card I) :=
        pow_le_pow_right₀ (by exact_mod_cast hB₀) (Nat.sub_le _ _)
      change ∑ w∈S',mass w≤_
      calc
        _ ≤ ∑ _w∈S',ρ*u^v := sum_le_sum hM
        _ = (S'.card:ℝ)*(ρ*u^v) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (k^q*(B:ℝ)^(Fintype.card I-q))*(ρ*u^v) :=
          mul_le_mul_of_nonneg_right hC' (mul_nonneg hρ (pow_nonneg hu _))
        _ = ρ*((B:ℝ)^(Fintype.card I-q))*(k^q*u^v) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hBP hρ) hNum
          (mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) (pow_nonneg hu _))
          (mul_nonneg hρ (pow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := by simp [k]
end
end JSP960.CriticalQuery.FixedSample
