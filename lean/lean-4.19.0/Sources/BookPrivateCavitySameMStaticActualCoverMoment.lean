module

public import BookPrivateCavitySameMStaticForestRosterSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual conditional capped same-M row kernel controls the number of retained
ordered connected mark tuples. No posterior closeness to the true process is used. -/
theorem actual_frozen_marked_cover_moment (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (s K : ℕ) (hN : 1≤Fintype.card V) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let M := exactOutsideFullBudget A sym b Base
    let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
    (∑ X∈cappedRowStates F uv d parity,
      rowWeight F R p uv M X*((frozenMarkedCover F s K uv d parity X).card:ℝ)) ≤
      ((200*Real.exp 4)*W)*forestMomentConst s*(Real.sqrt (Fintype.card V))^s := by
  classical
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let N := frozenNeighborhood F
  let M := exactOutsideFullBudget A sym b Base
  let z := pinActivityCap (Fintype.card V)
  let T := cappedRowStates F uv d parity
  let w := rowWeight F R p uv M
  let C := (200*Real.exp 4)*(∑ X∈T,w X)
  let n := (Fintype.card V:ℝ)
  let key := Finset V×List ℕ×List (List V)×(V→Bool)
  let mass (P : key) :=
    ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s)*
      (∑ X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2),w X)
  have hW (X : RowState V) : 0≤w X := by unfold w rowWeight; positivity
  have hC : 0≤C := by unfold C; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _=>hW x)
  have hMass (P : key) : 0≤mass P := by
    unfold mass
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _=>hW x)
  have hCount (X : RowState V) :
      ((frozenMarkedCover F s K uv d parity X).card:ℝ)≤
        ∑ P∈combinedForestRoster F s K,
          if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
            then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0 := by
    have hh := frozenMarkedCover_card_le_forest_sum F s K uv d parity X
    have he (P : key) :
        (((if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
          then (forestTouched P.1 P.2.2.1).card^(2*s) else 0):ℕ):ℝ)=
        if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
          then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0 := by split <;> simp
    exact_mod_cast hh
  have hPay (P : key) :
      (∑ X∈T,w X*(if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
        then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0))=mass P := by
    unfold mass cappedPinnedRows T
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases hPin : (forestPins P.1 P.2.2.1 P.2.2.2).1⊆X.1 ∧
        (forestPins P.1 P.2.2.1 P.2.2.2).2⊆X.2
    · simp [hPin,hX,mul_comm]
    · simp [hPin]
  have hForest : (∑ X∈T,w X*((frozenMarkedCover F s K uv d parity X).card:ℝ))≤
      ∑ P∈combinedForestRoster F s K,mass P := by
    calc
      _ ≤ ∑ X∈T,w X*(∑ P∈combinedForestRoster F s K,
          if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
            then ((forestTouched P.1 P.2.2.1).card:ℝ)^(2*s) else 0) :=
        Finset.sum_le_sum fun X _=>mul_le_mul_of_nonneg_left (hCount X) (hW X)
      _ = _ := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [hPay]
  have hn' : (1:ℝ)≤Fintype.card V := by exact_mod_cast hN
  have hn : 0<n := zero_lt_one.trans_le hn'
  have hs : 1≤Real.sqrt n := by
    exact Real.le_sqrt_of_sq_le (by norm_num; exact hn')
  have hzEq : 2*n*z=(13/5:ℝ)*Real.sqrt n := by
    have hh := Real.sq_sqrt hn.le
    unfold z pinActivityCap
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn),n]
    nlinarith [hh]
  refine hForest.trans ((combinedForest_weight_le F s K mass hMass).trans ?_)
  apply forest_mass_sum_le _ (Real.sqrt n) C hs hC s K
  intro i _ L _
  have h := actual_marked_forest_mass A sym b Base p d parity r uv hData hParity hZ hdLo hdHi hD
    hRoom hRoom' i (2*s) L (2*s)
  dsimp only at h
  unfold forestProfile
  change _≤C*((13/5:ℝ)*Real.sqrt n)^i*
    (((L+1:ℕ):ℝ)^(2*s)*((i+L:ℕ):ℝ)^(2*s+2*s)*(117/125:ℝ)^L)
  rw [←hzEq]
  exact h.trans_eq (by unfold C T w z n F R M; ring)

end JSP960.BookPrivateCavity.SameM
