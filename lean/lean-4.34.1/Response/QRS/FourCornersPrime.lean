module

public import Response.QRS.FourCorners
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section

/-!
# Prime-field four-corner test

Under unordered pair transport and a Latin response, every prime divisor
of the alphabet size supplies a *specified* field in which to test the
existence of any nonconstant group-valued witness.
-/
namespace Response.QRS.Corner

variable {A H : Type*} [AddCommGroup H] {P : Tables A} {o : A} {p : ℕ}

theorem prime_exponent [Finite A] (hm : MovesPairs P)
    (he : Function.Bijective (encode P o)) [Fact p.Prime]
    (hp : p ∣ Nat.card A) :
    ∀ u : Space P o, p • u = 0 := by
  let : Finite (Space P o) := Finite.of_surjective _ he.2
  rw [Nat.card_congr (Equiv.ofBijective _ he)] at hp
  obtain ⟨z,hz⟩ := exists_prime_addOrderOf_dvd_card' (G := Space P o) p hp
  have hne : z ≠ 0 := by
    intro e
    apply (Fact.out : p.Prime).ne_one
    exact hz.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr e)
  have hkill : p • z = 0 := hz ▸ addOrderOf_nsmul_eq_zero z
  obtain ⟨x,rfl⟩ := he.2 z
  have hx : x ≠ o := fun h => hne (h ▸ encode_origin P o)
  intro u
  obtain ⟨y,rfl⟩ := he.2 u
  by_cases hy : y = o
  · rw [hy,encode_origin,smul_zero]
  obtain ⟨g,hg,h⟩ := hm x o hx y o hy
  have law : Law P (fun a => encode P o (g a)) :=
    fun T hT => encode_law P o _ (hg T hT)
  obtain ⟨L,hL⟩ := factor o law
  have e := congrArg L hkill
  rw [map_nsmul,hL,map_zero] at e
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rwa [h1,h2,encode_origin,sub_zero] at e
  · rwa [h1,h2,encode_origin,zero_sub,smul_neg,neg_eq_zero] at e

/-- Solutions after fixing the value at the origin, with the usual
pointwise addition and scalar multiplication. -/
def readings (P : Tables A) (o : A) (p : ℕ) :
    Submodule (ZMod p) (A → ZMod p) where
  carrier := {f | Law P f ∧ f o = 0}
  zero_mem' := by
    constructor
    · intro T hT x x' y y'
      rfl
    · rfl
  add_mem' := by
    rintro f g ⟨hf,fo⟩ ⟨hg,go⟩
    constructor
    · intro T hT x x' y y'
      simp only [Pi.add_apply,add_sub_add_comm,hf T hT x x' y y',hg T hT x x' y y']
    · simp only [Pi.add_apply,fo,go,add_zero]
  smul_mem' := by
    rintro c f ⟨hf,fo⟩
    constructor
    · intro T hT x x' y y'
      simp only [Pi.smul_apply,← smul_sub,hf T hT x x' y y']
    · simp only [Pi.smul_apply,fo,smul_zero]

/-- In the field of the detected exponent the entire normalized
test space is the dual of the universal additive encoding. -/
theorem readings_dual (he : Function.Bijective (encode P o))
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Space P o)] :
    Nonempty (Module.Dual (ZMod p) (Space P o) ≃ₗ[ZMod p] readings P o p) := by
  let L : Module.Dual (ZMod p) (Space P o) →ₗ[ZMod p] readings P o p :=
    { toFun := fun g => ⟨fun x => g (encode P o x), by
        constructor
        · intro T hT x x' y y'
          rw [← map_sub,← map_sub,encode_law P o T hT x x' y y']
        · change g (encode P o o) = 0
          rw [encode_origin,map_zero]⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩⟩
  · intro a b e
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := he.2 z
    exact congrFun (congrArg Subtype.val e) x
  · intro f
    obtain ⟨g,hg⟩ := factor o (show Law P f.val from f.property.1)
    refine ⟨g.toZModLinearMap p, Subtype.ext ?_⟩
    funext x
    change g (encode P o x) = f.val x
    rw [hg, show f.val o = 0 from f.property.2, sub_zero]


private theorem field_card (he : Function.Bijective (encode P o))
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) (Space P o)]
    [Module.Finite (ZMod p) (Space P o)] :
    Nat.card A = p ^ Module.finrank (ZMod p) (readings P o p) := by
  obtain ⟨e⟩ := readings_dual he p
  have er := e.finrank_eq
  rw [Subspace.dual_finrank_eq] at er
  have c : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_congr (Equiv.ofBijective _ he), ← er,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Space P o), c]

/-- The dimension of the scalar test can never take an intermediate value. -/
theorem prime_dimension [Finite A] (hm : MovesPairs P)
    (he : Function.Bijective (encode P o)) [Fact p.Prime]
    (hp : p ∣ Nat.card A) :
    Nat.card A = p ^ Module.finrank (ZMod p) (readings P o p) := by
  let finU : Finite (Space P o) := Finite.of_surjective _ he.2
  let modU : Module (ZMod p) (Space P o) := AddCommGroup.zmodModule (prime_exponent hm he hp)
  let finMod : Module.Finite (ZMod p) (Space P o) := Module.Finite.of_finite
  exact @field_card A P o he p _ modU finMod

/-- Nontriviality of the universal quotient is detected by a *single*
specified prime divisor of the alphabet size. -/
theorem readings_test [Finite A] [Nontrivial A] (o : A) (hm : MovesPairs P)
    {T : A → A → A} (hT : P T) (ht : Latin T)
    [Fact p.Prime] (hp : p ∣ Nat.card A) :
    Nontrivial (readings P o p) ↔ Nontrivial (Space P o) := by
  constructor
  · intro hn
    obtain ⟨f,hf⟩ := exists_ne (0 : readings P o p)
    have hne : ∃ a b, f.val a ≠ f.val b := by
      by_contra! h
      exact hf (Subtype.ext (funext fun x => (h x o).trans f.property.2))
    have e := bijective_of_witness o hm hT ht (show Law P f.val from f.property.1) hne
    exact e.1.nontrivial
  · intro hn
    have d := prime_dimension hm (bijective_of_nontrivial o hm hT ht) hp
    by_contra h
    let : Subsingleton (readings P o p) := not_nontrivial_iff_subsingleton.mp h
    rw [Module.finrank_eq_zero_of_subsingleton, pow_zero] at d
    exact (Finite.one_lt_card (α := A)).ne d.symm

/-- Given a nonconstant witness in *any* additive group, solve a
linear system over a specified prime field instead. -/
theorem scalar_of_witness [Finite A] [Nontrivial A] (o : A) (hm : MovesPairs P)
    {T : A → A → A} (hT : P T) (ht : Latin T)
    [Fact p.Prime] (hp : p ∣ Nat.card A) {f : A → H}
    (hf : Law P f) (hne : ∃ a b, f a ≠ f b) :
    Nontrivial (readings P o p) :=
  (readings_test o hm hT ht hp).2 (bijective_of_witness o hm hT ht hf hne).1.nontrivial

theorem readings_dichotomy [Finite A] [Nontrivial A] (o : A) (hm : MovesPairs P)
    {T : A → A → A} (hT : P T) (ht : Latin T)
    [Fact p.Prime] (hp : p ∣ Nat.card A) :
    Module.finrank (ZMod p) (readings P o p) = 0 ∨
      Nat.card A = p ^ Module.finrank (ZMod p) (readings P o p) := by
  rcases subsingleton_or_nontrivial (readings P o p) with h | h
  · exact Or.inl (Module.finrank_eq_zero_of_subsingleton _ _)
  · have hn := (readings_test o hm hT ht hp).1 h
    exact Or.inr (prime_dimension hm (bijective_of_nontrivial o hm hT ht) hp)

end Response.QRS.Corner
