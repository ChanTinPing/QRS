module

public import CriticalQueryPhysicalOrderedAtom
public import CriticalQueryMixingConnectorPotential
@[expose] public section

/-! Mid-row microsteps of the physical ordered draw. After an
admissible sibling prefix the exact law of the next sibling is
uniform on the fresh row minus the earlier siblings. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def orderedDrawConcat : (j ℓ : ℕ)→Path (Option V) j→Path (Option V) ℓ→Path (Option V) (ℓ+j)
  | 0,_,_,b => b
  | j+1,ℓ,a,b => (a.1,orderedDrawConcat j ℓ a.2 b)

theorem ordered_draw_prefix_suffix_atoms (U : Finset V) (j ℓ : ℕ)
    (h : ℓ+j≤U.card) (a : Path (Option V) j) (b : Path (Option V) ℓ)
    (ha : orderedDrawAdmissible U j a) :
    let F := U\drawnOrderFinset j a
    let hsub : j≤U.card := (Nat.le_add_left j ℓ).trans h
    let hℓ : ℓ≤F.card := by
      obtain ⟨hn,hL,hS⟩:=ordered_draw_admissible_geometry U j a ha
      rw [card_sdiff_of_subset hS,drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hn,hL]
      omega
    (trueUniformOrderedDraw (ℓ+j) U h).mass (orderedDrawConcat j ℓ a b)=
      (trueUniformOrderedDraw j U hsub).mass a*(trueUniformOrderedDraw ℓ F hℓ).mass b := by
  dsimp only
  induction j generalizing U with
  | zero =>
    cases a
    simp [orderedDrawConcat,drawnOrderFinset,trueUniformOrderedDraw,nilLaw]
  | succ j ih =>
    obtain ⟨x,a⟩:=a
    cases x with
    | none => exact False.elim ha
    | some x =>
      obtain ⟨hx,hChild⟩:=ha
      have hk : ℓ+j≤(U.erase x).card := by have e := card_erase_add_one hx; omega
      have hj : j≤(U.erase x).card := (Nat.le_add_left j ℓ).trans hk
      have hF : U\drawnOrderFinset (j+1) (some x,a)= (U.erase x)\drawnOrderFinset j a := by
        ext y
        simp only [drawnOrderFinset,Option.elim_some,mem_sdiff,mem_insert,mem_erase]
        tauto
      simp only [orderedDrawConcat,trueUniformOrderedDraw,join,dite_eq_left hx]
      have hU : U.Nonempty := ⟨x,hx⟩
      simp only [uniformRootLaw_some_support,Option.elim_some,ite_eq_left hx]
      have hP : ℓ≤(U\drawnOrderFinset (j+1) (some x,a)).card := by
        have ha' : orderedDrawAdmissible U (j+1) (some x,a) := ⟨hx,hChild⟩
        obtain ⟨hN,hL,hS⟩:=ordered_draw_admissible_geometry U (j+1) (some x,a) ha'
        erw [card_sdiff_of_subset hS,drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hL]
        omega
      have hEq : (trueUniformOrderedDraw ℓ (U\drawnOrderFinset (j+1) (some x,a)) hP).mass b=
          (trueUniformOrderedDraw ℓ ((U.erase x)\drawnOrderFinset j a)
            (by rwa [←hF])).mass b := by
        congr 2
      change (1/(U.card:ℝ)) * (trueUniformOrderedDraw (ℓ+j) (U.erase x) hk).mass
          (orderedDrawConcat j ℓ a b)=
        (1/(U.card:ℝ)) * (trueUniformOrderedDraw j (U.erase x) hj).mass a *
          (trueUniformOrderedDraw ℓ (U\drawnOrderFinset (j+1) (some x,a)) hP).mass b
      rw [hEq,ih (U.erase x) hk a hChild]
      ring

theorem physical_ordered_next_child_dominated
    (D B : Finset V) (hBD : B⊆D) (j : ℕ) (a : Path (Option V) j)
    (_ha : orderedDrawAdmissible B j a)
    (hF : (B\drawnOrderFinset j a).Nonempty) (hD : D.Nonempty)
    (P : FiniteLaw V) (hP : P=uniformRootLaw D hD) (γ : ℝ) (hγ : 0≤γ)
    (hRatio : (D.card:ℝ)/((B\drawnOrderFinset j a).card:ℝ)≤γ) :
    ∀ z,(uniformRootLaw (B\drawnOrderFinset j a) hF).mass z≤γ*P.mass z := by
  rw [hP]
  exact uniform_subset_relative_to_full _ _ (sdiff_subset.trans hBD) hF hD γ hγ hRatio

#print axioms ordered_draw_prefix_suffix_atoms
#print axioms physical_ordered_next_child_dominated
end
end JSP960.CriticalQuery.FixedSample

