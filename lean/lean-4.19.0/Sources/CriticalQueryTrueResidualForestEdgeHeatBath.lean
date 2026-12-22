module

public import CriticalQueryTrueResidualForestPhysicalSwitchEnergy
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev FeasibleEdgeState (E : Type*) [DecidableEq E] (F : Finset E→Prop) := {s : Finset E // F s}

def edgeLawNorm (F : Finset E→Prop) (lmb : ℝ) : ℝ :=
  ∑ x : FeasibleEdgeState E F,lmb ^ (x.val.card)

theorem edge_law_norm_pos (F : Finset E→Prop) (hF : F ∅) (lmb : ℝ) (hlmb : 0≤lmb) :
    0<edgeLawNorm F lmb := by
  unfold edgeLawNorm
  have h := single_le_sum (f:=fun x : FeasibleEdgeState E F=>lmb^(x.val.card))
    (fun i _=>pow_nonneg hlmb _) (mem_univ (⟨∅,hF⟩ : FeasibleEdgeState E F))
  have h1 : (1:ℝ)≤∑ x : FeasibleEdgeState E F, lmb^(x.val.card) := by simpa using h
  exact zero_lt_one.trans_le h1

def edgeProductConditionedLaw (F : Finset E→Prop) (hF : F ∅) (p : ℝ) (hp : 0<p) (hp1 : p<1) :
    FiniteLaw (FeasibleEdgeState E F) := by
  let lmb := p/(1-p)
  have hlmb : 0<lmb := div_pos hp (sub_pos.mpr hp1)
  exact {
    mass := fun s=>lmb^s.val.card/edgeLawNorm F lmb
    nonneg := fun _=>div_nonneg (pow_nonneg hlmb.le _) (edge_law_norm_pos F hF lmb hlmb.le).le
    total := by
      rw [←sum_div]
      exact div_self (edge_law_norm_pos F hF lmb hlmb.le).ne'
  }

def edgeBirthNeighbor (x y : Finset E) : Prop :=
  ∃ e∉x,y=insert e x

def edgeHeatBathRate (p : ℝ) (x y : Finset E) : ℝ :=
  if edgeBirthNeighbor x y then p else
  if edgeBirthNeighbor y x then 1-p else 0

omit [Fintype E] in
theorem edge_birth_size {x y : Finset E} (h : edgeBirthNeighbor x y) :
    y.card=x.card+1 := by
  obtain ⟨e,he,rfl⟩ := h
  exact card_insert_of_notMem he

omit [Fintype E] in
theorem edge_heat_bath_rate_nonneg (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (x y : Finset E) :
    0≤edgeHeatBathRate p x y := by
  unfold edgeHeatBathRate
  split_ifs <;> linarith

theorem edge_product_conditioned_positive (F : Finset E→Prop) (hF : F ∅)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (s : FeasibleEdgeState E F) :
    0<(edgeProductConditionedLaw F hF p hp hp1).mass s := by
  have hl : 0<p/(1-p) := div_pos hp (sub_pos.mpr hp1)
  exact div_pos (pow_pos hl _) (edge_law_norm_pos F hF _ hl.le)

theorem edge_heat_bath_detailed_balance (F : Finset E→Prop) (hF : F ∅) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (x y : FeasibleEdgeState E F) :
    let q := edgeProductConditionedLaw F hF p hp hp1
    q.mass x*edgeHeatBathRate p x.val y.val=q.mass y*edgeHeatBathRate p y.val x.val := by
  dsimp only
  let lmb := p/(1-p)
  let Z := edgeLawNorm F lmb
  let q := edgeProductConditionedLaw F hF p hp hp1
  have hlmb : lmb*(1-p)=p := div_mul_cancel₀ _ (sub_pos.mpr hp1).ne'
  have hB (x y : FeasibleEdgeState E F) (hxy : edgeBirthNeighbor x.val y.val) :
      q.mass x*p=q.mass y*(1-p) := by
    change (lmb^x.val.card/Z)*p=(lmb^y.val.card/Z)*(1-p)
    rw [edge_birth_size hxy,pow_succ]
    calc
      _ = (lmb^x.val.card/Z)*(lmb*(1-p)) := by rw [hlmb]
      _ = _ := by ring
  by_cases hxy : edgeBirthNeighbor x.val y.val
  · have hyx : ¬edgeBirthNeighbor y.val x.val := fun h=>by
      have a := edge_birth_size hxy
      have b := edge_birth_size h
      omega
    simp only [edgeHeatBathRate,ite_eq_left hxy,ite_eq_right hyx]
    exact hB x y hxy
  · by_cases hyx : edgeBirthNeighbor y.val x.val
    · simp only [edgeHeatBathRate,ite_eq_right hxy,ite_eq_left hyx]
      exact (hB y x hyx).symm
    · simp [edgeHeatBathRate,hxy,hyx]

end
end JSP960.CriticalQuery.Predictable
