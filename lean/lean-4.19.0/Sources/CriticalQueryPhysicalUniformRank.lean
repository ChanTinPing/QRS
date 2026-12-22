module

public import CriticalQueryRankTapeEmbedding
@[expose] public section

/-! The full physical ordered row is a uniform injection of distinct
labels, not just its image or some selected one-dimensional marginals. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_rank_injection_nonempty (B : Finset V) (m : ℕ) (h : m≤B.card) :
    Nonempty (Fin m↪↥B) := by
  classical
  let P := trueUniformOrderedDraw m B h
  have hY : ∃ w,0<P.mass w := by
    by_contra hN
    have hz (w : Path (Option V) m) : P.mass w=0 :=
      le_antisymm (le_of_not_gt (fun hp=>hN ⟨w,hp⟩)) (P.nonneg w)
    have ht := P.total
    simp only [hz,sum_const_zero,zero_ne_one] at ht
  obtain ⟨w,hw⟩:=hY
  have hW : orderedDrawAdmissible B m w := by
    by_contra hh
    change 0<(trueUniformOrderedDraw m B h).mass w at hw
    rw [ordered_draw_atom,ite_eq_right hh] at hw
    exact lt_irrefl _ hw
  obtain ⟨a,_⟩:=admissible_rank_tape_has_injection B m w hW
  exact ⟨a⟩

theorem physical_ordered_row_is_uniform_injection (B : Finset V) (m : ℕ) (h : m≤B.card)
    [Fintype (Fin m↪↥B)] [Nonempty (Fin m↪↥B)] :
    trueUniformOrderedDraw m B h=mapLaw (uniformFinite (Fin m↪↥B)) (injectedRankTape B m) := by
  classical
  let P := trueUniformOrderedDraw m B h
  let A := univ.image (injectedRankTape B m)
  let c : ℝ := 1/(B.card.descFactorial m:ℝ)
  have hAtom (w) (hw : w∈A) : P.mass w=c := by
    obtain ⟨a,_,rfl⟩:=mem_image.mp hw
    dsimp only [P,c]
    rw [ordered_draw_atom,ite_eq_left (injected_rank_tape_admissible B m a)]
  have hZero (w) (hw : w∉A) : P.mass w=0 := by
    dsimp only [P]
    rw [ordered_draw_atom,ite_eq_right]
    intro ht
    obtain ⟨a,ha⟩:=admissible_rank_tape_has_injection B m w ht
    exact hw (mem_image.mpr ⟨a,mem_univ _,ha⟩)
  have hMass : (Fintype.card (Fin m↪↥B):ℝ)*c=1 := by
    have hA : A.card=Fintype.card (Fin m↪↥B) := by
      unfold A
      rw [card_image_of_injective _ (injected_rank_tape_injective B m),card_univ]
    calc
      _=(A.card:ℝ)*c := by rw [hA]
      _=∑ w∈A,P.mass w := by rw [sum_congr rfl hAtom,sum_const,nsmul_eq_mul]
      _=1 := by
        rw [←P.total]
        exact sum_subset (subset_univ A) (fun w _ hw=>hZero w hw)
  have hN : (Fintype.card (Fin m↪↥B):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hC : c=1/(Fintype.card (Fin m↪↥B):ℝ) :=
    (eq_div_iff hN).mpr (by rwa [mul_comm])
  apply eqLaw_of_mass
  funext w
  change P.mass w=∑ a,if injectedRankTape B m a=w then
    (uniformFinite (Fin m↪↥B)).mass a else 0
  by_cases hw : w∈A
  · rw [hAtom w hw,hC]
    obtain ⟨a,_,rfl⟩:=mem_image.mp hw
    simp only [(injected_rank_tape_injective B m).eq_iff,sum_ite_eq',mem_univ,ite_true,uniformFinite]
  · have hNone (a : Fin m↪↥B) : ¬injectedRankTape B m a=w :=
      fun hE=>hw (mem_image.mpr ⟨a,mem_univ _,hE⟩)
    simp only [hZero w hw,hNone,ite_false,sum_const_zero]

#print axioms physical_ordered_row_is_uniform_injection
end
end JSP960.CriticalQuery.FixedSample

