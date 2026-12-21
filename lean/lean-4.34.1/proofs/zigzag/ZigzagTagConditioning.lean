module

public import ZigzagTagProductLaw
@[expose] public section

/-! Ordered conditioning in the private-tag cube. An event is
independent of avoidance rules supported on coordinates disjoint from
its own support. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I : Type} [DecidableEq X]

theorem oddsProbability_sdiff (B F : Finset X) (odds : X → ℝ) (P : Finset X → Prop)
    (hF : F ⊆ B) (nn : ∀ x, 0 ≤ odds x) :
    oddsProbability B odds (fun S => P (S\F)) = oddsProbability (B\F) odds P := by
  let g (S : Finset X) : ℝ := if P S then 1 else 0
  have split := oddsSum_split B F odds (fun _ => 1) g hF
  simp only [one_mul,oddsNormaliser_sum] at split
  have norm : oddsNormaliser B odds = oddsNormaliser F odds * oddsNormaliser (B\F) odds := by
    unfold oddsNormaliser
    conv_lhs => rw [← sdiff_union_of_subset hF,prod_union disjoint_sdiff_self_left,mul_comm]
  have pos : 0 < oddsNormaliser F odds := by
    unfold oddsNormaliser
    exact prod_pos fun x _ => by linarith [nn x]
  unfold oddsProbability
  change oddsSum B odds (fun S => g (S\F)) / oddsNormaliser B odds =
    oddsSum (B\F) odds g/oddsNormaliser (B\F) odds
  rw [split,norm,mul_div_mul_left _ _ pos.ne']

omit [DecidableEq X] in
theorem oddsProbability_congr (B : Finset X) (odds : X → ℝ) {P Q : Finset X → Prop}
    (h : ∀ S ⊆ B, P S ↔ Q S) : oddsProbability B odds P = oddsProbability B odds Q := by
  unfold oddsProbability oddsSum
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have e := h S (mem_powerset.mp hS)
  dsimp only
  by_cases hp : P S
  · rw [ite_eq_left hp,ite_eq_left (e.mp hp)]
  · rw [ite_eq_right hp,ite_eq_right (fun h => hp (e.mpr h))]

def cubeAvoid (support : I → Finset X) (T : Finset I) (S : Finset X) : Prop :=
  ∀ i ∈ T, ¬ support i ⊆ S

theorem cubeAvoid_independent (B F : Finset X) (odds : X → ℝ) (support : I → Finset X) (T : Finset I)
    (hF : F ⊆ B) (nn : ∀ x, 0 ≤ odds x) (dis : ∀ i ∈ T, Disjoint (support i) F) :
    oddsProbability B odds (fun S => F ⊆ S ∧ cubeAvoid support T S) =
      oddsProbability B odds (fun S => F ⊆ S)*oddsProbability B odds (cubeAvoid support T) := by
  have eq (S : Finset X) : cubeAvoid support T S ↔ cubeAvoid support T (S\F) := by
    constructor
    · exact fun h i hi hs => h i hi (hs.trans sdiff_subset)
    · intro h i hi hs
      apply h i hi
      exact fun e he => mem_sdiff.mpr ⟨hs he,fun eF => disjoint_left.mp (dis i hi) he eF⟩
  rw [oddsProbability_congr B odds (P:=fun S => F ⊆ S ∧ cubeAvoid support T S)
      (Q:=fun S => F ⊆ S ∧ cubeAvoid support T (S\F)) (fun S _ => and_congr_right (fun _ => eq S)),
    oddsProbability_force B F odds (cubeAvoid support T) hF nn,
    ← oddsProbability_sdiff B F odds (cubeAvoid support T) hF nn]
  congr 1
  exact oddsProbability_congr B odds (fun S _ => (eq S).symm)

omit [DecidableEq X] in
theorem oddsProbability_sub_event (B : Finset X) (odds : X → ℝ) (P Q : Finset X → Prop) :
    oddsProbability B odds (fun S => P S ∧ ¬ Q S) =
      oddsProbability B odds P - oddsProbability B odds (fun S => P S ∧ Q S) := by
  unfold oddsProbability oddsSum
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  by_cases hp : P S <;> by_cases hq : Q S <;> simp [hp,hq]

/-- The exact hazard ratio when conditioning first on avoiding all the
nonneighbors. The nonneighbor support condition supplies the leading
unconditional monomial probability. -/
theorem cubeAvoid_hazard_ratio (B F : Finset X) (odds : X → ℝ) (support : I → Finset X) (N J : Finset I)
    (hF : F ⊆ B) (nn : ∀ x, 0 ≤ odds x) (dis : ∀ i ∈ N, Disjoint (support i) F)
    (positive : 0 < oddsProbability B odds (cubeAvoid support N))
    (pF : 0 < oddsProbability B odds (fun S => F ⊆ S)) :
    let M := (fun S : Finset X => ∃ j ∈ J, support j ⊆ S)
    let p := oddsProbability B odds (fun S => F ⊆ S)
    let r := oddsProbability B odds (cubeAvoid support N)
    let u := oddsProbability B odds (fun S => cubeAvoid support N S ∧ M S)/r
    let v := oddsProbability B odds (fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ M S)/(p*r)
    oddsProbability B odds (fun S => F ⊆ S ∧ cubeAvoid support (N ∪ J) S)/
        oddsProbability B odds (cubeAvoid support (N ∪ J)) = p*((1-v)/(1-u)) := by
  intro M p r u v
  have hr : r ≠ 0 := positive.ne'
  have hp : p ≠ 0 := pF.ne'
  have e (S : Finset X) : cubeAvoid support (N ∪ J) S ↔ cubeAvoid support N S ∧ ¬ M S := by
    simp only [cubeAvoid,mem_union,M]
    constructor
    · intro h
      refine ⟨fun i hi => h i (Or.inl hi),?_⟩
      rintro ⟨i,hi,subset⟩
      exact h i (Or.inr hi) subset
    · rintro ⟨h,h'⟩ i (hi|hi)
      · exact h i hi
      · exact fun sub => h' ⟨i,hi,sub⟩
  have den : oddsProbability B odds (cubeAvoid support (N ∪ J)) = r*(1-u) := by
    rw [oddsProbability_congr B odds (fun S _ => e S),oddsProbability_sub_event]
    change r - _ = r*(1-u)
    unfold u
    field_simp [hr]
  have num : oddsProbability B odds (fun S => F ⊆ S ∧ cubeAvoid support (N ∪ J) S) = p*r*(1-v) := by
    rw [oddsProbability_congr B odds
      (Q:=fun S => (F ⊆ S ∧ cubeAvoid support N S) ∧ ¬ M S) (fun S _ => by rw [e S,and_assoc]),oddsProbability_sub_event,
      cubeAvoid_independent B F odds support N hF nn dis]
    change p*r - _ = p*r*(1-v)
    unfold v
    field_simp [hr,hp]
  rw [num,den,show p*r*(1-v) = r*(p*(1-v)) by ring,mul_div_mul_left _ _ positive.ne',mul_div_assoc]

end Response.Zigzag.Replica.FibreRepair
