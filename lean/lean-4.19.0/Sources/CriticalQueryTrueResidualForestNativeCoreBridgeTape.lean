module

public import CriticalQueryTrueResidualForestNativeCoreBridgeMass
public import CriticalQueryReferenceVetoDependency
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev ForestBridgeWitness (V : Type*) (j : ℕ) :=
  V × V × Finset V × Finset V × (Fin j → V)

def forestBridgeTapeOK (G : SimpleGraph V) (S : Finset (Finset V)) {j : ℕ}
    (z : ForestBridgeWitness V j) : Prop :=
  let (x,y,F,D,g) := z
  F∈S ∧ D∈S ∧ x∈F ∧ y∈D ∧ Disjoint F D ∧
  Disjoint (F∪D) (univ.image g) ∧ Function.Injective g ∧
    forestOpenTapeWeight (forestAdjMatrix G) j x y g=1

def forestBridgeTapeSites {j : ℕ} (z : ForestBridgeWitness V j) : Finset V :=
  let (_,_,F,D,g) := z
  (F∪D)∪univ.image g

def forestBridgeRootWeight (S : Finset (Finset V)) (q : ℝ) (x : V) : ℝ :=
  ∑ F∈S,q^F.card*(if x∈F then 1 else 0)

theorem forest_bridge_tape_sum (G : SimpleGraph V) (S : Finset (Finset V)) (j : ℕ)
    (q : ℝ) (hq : 0≤q) (hq₁ : q≤1) :
    eventProb (bitField q hq hq₁)
      (fun w=>∃ z : ForestBridgeWitness V j,forestBridgeTapeOK G S z ∧ allPresent (forestBridgeTapeSites z) w)≤
    ∑ x : V,∑ y : V,forestBridgeRootWeight S q x*forestBridgeRootWeight S q y*
      q^j*forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) (j+1) x := by
  classical
  let A := forestAdjMatrix G
  let P := bitField (E:=V) q hq hq₁
  let E (z : ForestBridgeWitness V j) w := forestBridgeTapeOK G S z ∧ allPresent (forestBridgeTapeSites z) w
  let wgt : ForestBridgeWitness V j→ℝ := fun (x,y,F,D,g)=>
    (if F ∈ S then q^F.card*(if x∈F then 1 else 0) else 0)*
    (if D ∈ S then q^D.card*(if y∈D then 1 else 0) else 0)*
    q^j*forestOpenTapeWeight A j x y g
  have hpoint (z : ForestBridgeWitness V j) : eventProb P (E z)≤wgt z := by
    rcases z with ⟨x,y,F,D,g⟩
    by_cases h : forestBridgeTapeOK G S (x,y,F,D,g)
    · change F∈S ∧ D∈S ∧ x∈F ∧ y∈D ∧ Disjoint F D ∧ Disjoint (F∪D) (univ.image g) ∧
        Function.Injective g ∧ forestOpenTapeWeight A j x y g=1 at h
      obtain ⟨hF,hD,hx,hy,hd,hd',hg,hA⟩ := h
      have hCard := card_union_of_disjoint hd'
      rw [card_union_of_disjoint hd,card_image_of_injective _ hg,card_univ,Fintype.card_fin] at hCard
      unfold E P
      rw [show (fun w=>forestBridgeTapeOK G S (x,y,F,D,g) ∧ allPresent (forestBridgeTapeSites (x,y,F,D,g)) w) =
          allPresent (forestBridgeTapeSites (x,y,F,D,g)) from by funext w; rw [propext (and_iff_right ⟨hF,hD,hx,hy,hd,hd',hg,hA⟩)]]
      rw [eventProb_all_present]
      change q^((F∪D)∪univ.image g).card≤_
      rw [hCard]
      simp [wgt,hF,hD,hx,hy,hA,pow_add]
    · have hz : eventProb P (E (x,y,F,D,g))=0 := by
        unfold eventProb E
        simp [h]
      rw [hz]
      have hA : ∀ x y,0≤A x y := by intro x y; unfold A forestAdjMatrix; split <;> positivity
      have hP := forest_open_tape_weight_nonneg A hA j x y g
      dsimp only [wgt]
      by_cases hF : F∈S <;> by_cases hD : D∈S <;> by_cases hx : x∈F <;> by_cases hy : y∈D <;> (simp [hF,hD,hx,hy]; try positivity)
  have hUnion := eventProb_union_le P (univ : Finset (ForestBridgeWitness V j)) E
  simp only [mem_univ,true_and] at hUnion
  refine hUnion.trans ((sum_le_sum fun z _=>hpoint z).trans_eq ?_)
  unfold wgt
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  let a := fun F : Finset V => if F∈S then q^F.card*(if x∈F then 1 else 0) else 0
  let b := fun F : Finset V => if F∈S then q^F.card*(if y∈F then 1 else 0) else 0
  let T := forestKernelIterate univ A (forestPointAtom y) (j+1) x
  change (∑ F : Finset V,∑ D : Finset V,∑ g : Fin j → V,a F*b D*q^j*forestOpenTapeWeight A j x y g) = _
  have hab : (∑ F : Finset V,a F)=forestBridgeRootWeight S q x ∧
      (∑ D : Finset V,b D)=forestBridgeRootWeight S q y := by
    constructor <;> simp only [a,b,forestBridgeRootWeight,←sum_filter,filter_mem_eq_inter,univ_inter]
  calc
    _ = ∑ F : Finset V,∑ D : Finset V,a F*b D*q^j*T := by
      apply sum_congr rfl
      intro F _
      apply sum_congr rfl
      intro D _
      rw [←mul_sum,forest_open_tape_expectation]
    _ = (∑ F : Finset V,a F)*(∑ D : Finset V,b D)*q^j*T := by
      rw [sum_mul,sum_mul,sum_mul]
      apply sum_congr rfl
      intro F _
      rw [mul_sum,sum_mul,sum_mul]
    _ = _ := by rw [hab.1,hab.2]

theorem forest_any_bridge_tape_prob (G : SimpleGraph V) (S : Finset (Finset V))
    (q lam nu : ℝ) (φ : V→ℝ) (R : ℝ) (hq : 0<q) (hq₁ : q≤1) (hl : 0<lam)
    (hν : nu=q*lam) (hν₁ : nu<1)
    (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hC : ∀x,forestBridgeRootWeight S q x≤R) (M : ℕ) :
    eventProb (bitField q hq.le hq₁)
      (fun w=>∃ j<M,∃ z : ForestBridgeWitness V j,
        forestBridgeTapeOK G S z ∧ allPresent (forestBridgeTapeSites z) w)≤
    4*(Fintype.card V:ℝ)*R^2/(q*(1-nu)) := by
  let E (j : ℕ) (w : V→Bool) := ∃ z : ForestBridgeWitness V j,
    forestBridgeTapeOK G S z ∧ allPresent (forestBridgeTapeSites z) w
  have hE := eventProb_union_le (bitField q hq.le hq₁) (range M) E
  simp only [E,mem_range] at hE
  refine hE.trans ((sum_le_sum fun j _=>forest_bridge_tape_sum G S j q hq.le hq₁).trans ?_)
  apply forest_core_bridge_mass_power _ q lam nu φ (forestBridgeRootWeight S q) R hq hl hν hν₁
    (fun x y=>by unfold forestAdjMatrix; split <;> positivity) hφ hev
  intro x
  refine ⟨?_,hC x⟩
  unfold forestBridgeRootWeight
  exact sum_nonneg fun F _=>mul_nonneg (pow_nonneg hq.le _) (by split <;> positivity)

#print axioms forest_bridge_tape_sum
#print axioms forest_any_bridge_tape_prob
end
end JSP960.CriticalQuery.FixedSample
