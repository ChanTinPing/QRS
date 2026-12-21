module

public import CriticalQueryActualOrdinalChildCap
public import CriticalQueryActualShortComponents
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def ordinalClosedParentStep (B : AbstractOrdinalFIFO) (x : ℕ) : Finset ℕ :=
  insert x (ordinalChildSet B x∪(B.parent x).toFinset)

theorem ordinal_closed_parent_step_card (B : AbstractOrdinalFIFO) (cap : ℕ)
    (hB : ordinalCapInvariant B cap) (x : ℕ) : (ordinalClosedParentStep B x).card≤cap+2 := by
  have hp : (B.parent x).toFinset.card≤1 := by
    cases h : B.parent x <;> simp [h]
  calc
    _≤((ordinalChildSet B x∪(B.parent x).toFinset).card)+1 := card_insert_le _ _
    _≤_ := by
      have h := card_union_le (ordinalChildSet B x) (B.parent x).toFinset
      have H := hB.2.2.2 x
      omega

theorem ordinal_mem_closed_step_iff (B : AbstractOrdinalFIFO) (x y : ℕ) :
    y∈ordinalClosedParentStep B x ↔ y=x ∨ (y<B.known ∧ B.parent y=some x) ∨
      B.parent x=some y := by
  simp [ordinalClosedParentStep,ordinalChildSet,eq_comm (a:=some y)]

theorem ordinal_closed_step_symm_known (B : AbstractOrdinalFIFO) {x y : ℕ}
    (hx : x<B.known) (hy : y<B.known) :
    y∈ordinalClosedParentStep B x ↔ x∈ordinalClosedParentStep B y := by
  simp only [ordinal_mem_closed_step_iff,true_and,hx,hy]
  constructor <;> rintro (h|h|h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

def ordinalClosedBall (B : AbstractOrdinalFIFO) : ℕ→ℕ→Finset ℕ
  | 0,x=>{x}
  | n+1,x=>(ordinalClosedParentStep B x).biUnion (ordinalClosedBall B n)

theorem ordinal_closed_ball_card (B : AbstractOrdinalFIFO) (cap : ℕ)
    (hB : ordinalCapInvariant B cap) (s x : ℕ) :
    (ordinalClosedBall B s x).card≤(cap+2)^s := by
  induction s generalizing x with
  | zero => simp [ordinalClosedBall]
  | succ s ih =>
    change ((ordinalClosedParentStep B x).biUnion (ordinalClosedBall B s)).card≤_
    calc
      _≤(ordinalClosedParentStep B x).card*(cap+2)^s := card_biUnion_le_card_mul _ _ _ (fun y _=>ih y)
      _≤_ := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (ordinal_closed_parent_step_card B cap hB x)

theorem ordinal_closed_ball_mono (B : AbstractOrdinalFIFO) {a b : ℕ} (h : a≤b) (x : ℕ) :
    ordinalClosedBall B a x ⊆ ordinalClosedBall B b x := by
  induction h with
  | refl => exact Subset.rfl
  | step h ih =>
    intro y hy
    exact mem_biUnion.mpr ⟨x,(ordinal_mem_closed_step_iff _ _ _).mpr (Or.inl rfl),ih hy⟩

theorem ordinal_closed_ball_concat (B : AbstractOrdinalFIFO) {a b x y z : ℕ}
    (hxy : y∈ordinalClosedBall B a x) (hyz : z∈ordinalClosedBall B b y) :
    z∈ordinalClosedBall B (a+b) x := by
  induction a generalizing x with
  | zero =>
    have he : y=x := mem_singleton.mp hxy
    subst y
    simpa using hyz
  | succ a ih =>
    change y∈(ordinalClosedParentStep B x).biUnion (ordinalClosedBall B a) at hxy
    obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hxy
    rw [Nat.succ_add]
    exact mem_biUnion.mpr ⟨u,hu,ih hy⟩

theorem ordinal_closed_ball_one (B : AbstractOrdinalFIFO) (x y : ℕ)
    (h : y∈ordinalClosedParentStep B x) : y∈ordinalClosedBall B 1 x :=
  mem_biUnion.mpr ⟨y,h,mem_singleton_self _⟩

theorem ordinal_closed_ball_symm (B : AbstractOrdinalFIFO) (hB : ordinalInvariant B)
    {a x y : ℕ} (hx : x<B.known) (hxy : y∈ordinalClosedBall B a x) :
    x∈ordinalClosedBall B a y := by
  induction a generalizing x with
  | zero => simpa only [ordinalClosedBall,mem_singleton,eq_comm] using hxy
  | succ a ih =>
    obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hxy
    have hZ : z<B.known := by
      rcases (ordinal_mem_closed_step_iff _ _ _).mp hz with h|h|h
      · exact h ▸ hx
      · exact h.1
      · exact (hB.2 _ _ h).trans hx
    have hXZ := (ordinal_closed_step_symm_known B hx hZ).mp hz
    exact ordinal_closed_ball_concat B (ih hZ hy) (ordinal_closed_ball_one B z x hXZ)

#print axioms ordinal_closed_ball_card
#print axioms ordinal_closed_ball_symm
end
end JSP960.CriticalQuery.FixedSample
