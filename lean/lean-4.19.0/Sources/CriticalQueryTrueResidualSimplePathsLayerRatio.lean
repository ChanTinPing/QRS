module

public import CriticalQueryTrueResidualSimplePathsClosedRoster
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {Root : Type u} {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

def p3AbortConstant (s₀ : ℕ) : ℝ :=
  (s₀+4:ℝ)^(2*s₀+2) + 9*(2^8*3:ℝ)*(3*s₀+2:ℝ)^(3*s₀+2)

theorem p3_early_word_seed_ratio
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (focus : (Fin n×Fin n)→Root→Finset (HostEdge g)) (r s : Root)
    (fuel : ℕ) (t : ℝ) (S : Finset (Fin n×Fin n)) (z x : Fin n) (σ D : ℝ) (s₀ a b c : ℕ)
    (hReg : ∀ q∈S,∀ r,Regular (physicalCall (p3LayerCall (L:=L) (os:=os) focus r q)))
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (hM2 : (M:ℝ)≤2*D) (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hD : 1≤D) (hS₀ : 4≤s₀)
    (hDen : (n:ℝ)^2*(t4CutP n)^3/2≤(S.card:ℝ)) :
    let W := p3ClosedLayer (L:=L) (os:=os) focus fuel t S r s z x σ D s₀ a b c
    let d := a+b+c
    (W.card:ℝ)/(S.card:ℝ)≤p3AbortConstant s₀*(n:ℝ)^σ*((d:ℝ)+6)^2*
      (if d<s₀ then 2*D^d*t4CutP n else (4*D)^(d-s₀)) := by
  classical
  dsimp only
  let W := p3ClosedLayer (L:=L) (os:=os) focus fuel t S r s z x σ D s₀ a b c
  let d := a+b+c
  let J := p3AbortConstant s₀
  have hJ : 0≤J := by unfold J p3AbortConstant; positivity
  have hDen0 : 0<(S.card:ℝ) := (show 0<(n:ℝ)^2*(t4CutP n)^3/2 by positivity).trans_le hDen
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD
  let I := fun k=>p3_closed_layer_iff (L:=L) (os:=os) focus fuel t S r s z x σ D s₀ a b c k
  change (W.card:ℝ)/(S.card:ℝ)≤J*(n:ℝ)^σ*((d:ℝ)+6)^2*
      (if d<s₀ then 2*D^d*t4CutP n else (4*D)^(d-s₀))
  by_cases hCut : d<s₀
  · rw [ite_eq_left hCut]
    have hh := p3_joint_short_bucket_count a b c σ D z x hD0.le hp.le W (g:=g) (by
      intro k hk
      have hr := ((I k).mp hk).2.1
      exact ⟨route_length _ _ _ hr.1,route_length _ _ _ hr.2.1⟩) (by
      intro k hk
      have he := ((I k).mp hk).2.2.2
      unfold p3LayerChart at he
      dsimp only at he
      rw [ite_eq_left hCut] at he
      exact he)
    have hRatio : ((n:ℝ)^2*(t4CutP n)^3)/(S.card:ℝ)≤2 := (div_le_iff₀ hDen0).mpr (by linarith)
    have hKn : ((d+4:ℕ):ℝ)^(2*d+2)≤J := by
      have hd : d≤s₀ := hCut.le
      have hdR : ((d+4:ℕ):ℝ)≤s₀+4 := by exact_mod_cast Nat.add_le_add_right hd 4
      have hBase : 1≤(s₀+4:ℝ) := by
        have hnn : 0≤(s₀:ℝ) := by positivity
        linarith
      unfold J p3AbortConstant
      calc
        _≤(s₀+4:ℝ)^(2*d+2) := pow_le_pow_left₀ (by positivity) hdR _
        _≤(s₀+4:ℝ)^(2*s₀+2) := pow_le_pow_right₀ hBase (by omega)
        _≤_ := le_add_of_nonneg_right (by positivity)
    have hSq : 1≤((d:ℝ)+6)^2 := by nlinarith [sq_nonneg (d:ℝ),show 0≤(d:ℝ) by positivity]
    have hx : 0≤(n:ℝ)^σ*D^d*t4CutP n := by positivity
    calc
      _≤_ := div_le_div_of_nonneg_right hh hDen0.le
      _=((d+4:ℕ):ℝ)^(2*d+2)*(((n:ℝ)^2*(t4CutP n)^3)/(S.card:ℝ))*
        ((n:ℝ)^σ*D^d*t4CutP n) := by unfold d; ring
      _≤J*2*((n:ℝ)^σ*D^d*t4CutP n) := mul_le_mul_of_nonneg_right
        (mul_le_mul hKn hRatio (by positivity) hJ) hx
      _=J*(n:ℝ)^σ*(2*D^d*t4CutP n) := by ring
      _≤_ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_mul_of_one_le_right (by positivity) hSq
  · rw [ite_eq_right hCut]
    by_cases hW : W.Nonempty
    · obtain ⟨k,hk⟩:=hW
      obtain ⟨X,hR,hS,hX,_⟩:=((I k).mp hk).2.2.1
      have hRoot : ∀ q∈S,p3LayerCall (L:=L) (os:=os) focus r q=p3LayerCall focus s q ∨ a=0 := by
        intro q hq
        by_cases he : r=s
        · exact Or.inl (he ▸ rfl)
        · right
          have hAbs := X.hRoots (fun hh=>he (hR.symm.trans (hh.trans hS)))
          have hLen := route_length _ _ _ (((I k).mp hk).2.1.1)
          have h := congrArg (fun p : DegreeForkWords os=>p.1.length) hX
          change X.stem.length=k.2.1.length at h
          simpa [hAbs,hLen] using h.symm
      let V (q : Fin n×Fin n) : Finset ℕ := {z.val,x.val,q.1.val,q.2.val}
      have hV (q : Fin n×Fin n) (_ : q∈S) : (V q).card≤4 ∧ ∀ j∈V q,j<n := by
        constructor
        · exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) _).trans
            ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _).trans (by simp)))
        · intro j hj
          simp only [V,Finset.mem_insert,Finset.mem_singleton] at hj
          rcases hj with rfl|rfl|rfl|rfl <;> exact Fin.isLt _
      have hh := p3_joint_long_bucket_count hw M hM a b c s₀ (Nat.le_of_not_gt hCut) hS₀ σ z S W
        (p3LayerCall (L:=L) (os:=os) focus r) (p3LayerCall focus s) V hV
        (fun q hq=>⟨hReg q hq r,hReg q hq s⟩) hRoot hRange (fun k hk=>((I k).mp hk).1)
        (fun k hk=>((I k).mp hk).2.1) (by
          intro k hk
          have h := ((I k).mp hk).2.2.2
          unfold p3LayerChart at h
          dsimp only at h
          rw [ite_eq_right hCut] at h
          exact h)
      have hM' : (2*(M:ℝ))^(d-s₀)≤(4*D)^(d-s₀) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hSq : (3*((d-s₀:ℕ):ℝ)+5)^2≤9*((d:ℝ)+6)^2 := by
        have hNat : (d-s₀:ℕ)≤d := Nat.sub_le _ _
        have hReal : ((d-s₀:ℕ):ℝ)≤d := by exact_mod_cast hNat
        calc
          _≤(3*((d:ℝ)+6))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
          _=_ := by ring
      have hJL : 9*(2^8*3:ℝ)*(3*s₀+2:ℝ)^(3*s₀+2)≤J := by
        unfold J p3AbortConstant
        exact le_add_of_nonneg_left (by positivity)
      let P := (2^8*3:ℝ)*(3*s₀+2:ℝ)^(3*s₀+2)*(n:ℝ)^σ
      have hPos : 0≤P := by unfold P; positivity
      have hB : P*(3*((d-s₀:ℕ):ℝ)+5)^2≤J*(n:ℝ)^σ*((d:ℝ)+6)^2 := by
        calc
          _≤P*(9*((d:ℝ)+6)^2) := mul_le_mul_of_nonneg_left hSq hPos
          _=(9*(2^8*3:ℝ)*(3*s₀+2:ℝ)^(3*s₀+2))*(n:ℝ)^σ*((d:ℝ)+6)^2 := by unfold P; ring
          _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJL (by positivity)) (by positivity)
      calc
        _≤_ := div_le_div_of_nonneg_right hh hDen0.le
        _=(2*(M:ℝ))^(d-s₀)*(P*(3*((d-s₀:ℕ):ℝ)+5)^2) := by
          dsimp only [d,P]
          field_simp
        _≤(4*D)^(d-s₀)*(J*(n:ℝ)^σ*((d:ℝ)+6)^2) :=
          mul_le_mul hM' hB (by positivity) (by positivity)
        _=_ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW,Finset.card_empty,Nat.cast_zero,zero_div]
      positivity

end
end JSP960.TerminalDegreeAdaptive.ManySpines

