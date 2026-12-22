module

public import BookPrivateCavitySameMReservoirTwoMask
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def commonNeighbors (A : V→V→Bool) (x y : V) : Finset V :=
  Finset.univ.filter (fun w => A x w=true ∧ A y w=true)

def noncrossOrdered (S : Finset V) : Finset (V×V) :=
  ((S ×ˢ S) ∪ (Sᶜ ×ˢ Sᶜ)).filter (fun xy => xy.1≠xy.2)

def lowNoncross (A : V→V→Bool) (S : Finset V) : Finset (V×V) :=
  (noncrossOrdered S).filter (fun xy => (commonNeighbors A xy.1 xy.2).card ≤ 1)

omit [DecidableEq V] in
theorem commonNeighbors_count (A : V→V→Bool) (x y : V) :
    ((commonNeighbors A x y).card:ℝ)=∑ w,edgeWeight A x w*edgeWeight A y w := by
  unfold commonNeighbors
  rw [Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun w _ => by by_cases hx : A x w=true <;>
    (by_cases hy : A y w=true <;> simp [edgeWeight,hx,hy]))

omit [DecidableEq V] in
theorem total_commonNeighbors_count (A : V→V→Bool) (hSym : ∀ x y,A x y=A y x) :
    (∑ xy : V×V, ((commonNeighbors A xy.1 xy.2).card:ℝ))=
      ∑ w,(degreeReal A w)^2 := by
  simp_rw [commonNeighbors_count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have hz (x : V) : edgeWeight A x w=edgeWeight A w x := by simp [edgeWeight,hSym x w]
  simp_rw [hz,degreeReal_sum,pow_two]
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,←Finset.sum_mul]

theorem noncrossOrdered_card (S : Finset V) :
    ((noncrossOrdered S).card:ℝ) =
      (S.card:ℝ)^2+((Fintype.card V:ℝ)-S.card)^2-Fintype.card V := by
  let U := (S ×ˢ S) ∪ (Sᶜ ×ˢ Sᶜ)
  have hd : Disjoint (S ×ˢ S) (Sᶜ ×ˢ Sᶜ) := by
    apply Finset.disjoint_left.mpr
    intro xy hx hy
    exact (Finset.mem_compl.mp (Finset.mem_product.mp hy).1) (Finset.mem_product.mp hx).1
  have hdiag : U.filter (fun xy => ¬xy.1≠xy.2) =
      (Finset.univ : Finset V).image (fun x => (x,x)) := by
    ext xy
    constructor
    · intro hh
      have h := not_ne_iff.mp (Finset.mem_filter.mp hh).2
      exact Finset.mem_image.mpr ⟨xy.1,Finset.mem_univ _,Prod.ext rfl h⟩
    · intro hh
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hh
      refine Finset.mem_filter.mpr ⟨?_, by simp⟩
      by_cases hx : x∈S
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hx,hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hx, Finset.mem_compl.mpr hx⟩)
  have hC := Finset.card_filter_add_card_filter_not (s:=U) (fun xy : V×V => xy.1≠xy.2)
  change (noncrossOrdered S).card+(U.filter (fun xy => ¬xy.1≠xy.2)).card=U.card at hC
  have hj : Function.Injective (fun x:V => (x,x)) := fun _ _ h => congrArg Prod.fst h
  rw [hdiag,Finset.card_image_of_injective _ hj,Finset.card_univ] at hC
  simp only [U,Finset.card_union_of_disjoint hd,Finset.card_product,Finset.card_compl] at hC
  have he := congrArg (fun x:ℕ => (x:ℝ)) hC
  push_cast [Nat.cast_sub (Finset.card_le_univ S)] at he
  nlinarith

theorem lowNoncross_card (A : V→V→Bool) (S : Finset V) (d : ℝ)
    (hD : ∀ x, degreeReal A x≤d) (hSym : ∀ x y,A x y=A y x)
    (hscale : d^2≤(3/5:ℝ)*Fintype.card V) :
    (Fintype.card V:ℝ)^2/5-Fintype.card V ≤ (lowNoncross A S).card := by
  classical
  let U := noncrossOrdered S
  let Hi := U.filter (fun xy => ¬(commonNeighbors A xy.1 xy.2).card≤1)
  have hHi : (Hi.card:ℝ)*2≤∑ xy : V×V, ((commonNeighbors A xy.1 xy.2).card:ℝ) := by
    calc
      _ = ∑ _∈Hi, (2:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ xy∈Hi, ((commonNeighbors A xy.1 xy.2).card:ℝ) := by
        refine Finset.sum_le_sum fun xy hxy => ?_
        exact_mod_cast (show 2≤(commonNeighbors A xy.1 xy.2).card by
          have hh := (Finset.mem_filter.mp hxy).2
          omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [total_commonNeighbors_count A hSym] at hHi
  have hsum : (∑ w, (degreeReal A w)^2)≤ (Fintype.card V:ℝ)*((3/5:ℝ)*Fintype.card V) := by
    calc
      _ ≤ ∑ _ : V, (3/5:ℝ)*Fintype.card V := by
        refine Finset.sum_le_sum fun w _ => (pow_le_pow_left₀ (by unfold degreeReal; positivity) (hD w) 2).trans hscale
      _ = _ := by simp [nsmul_eq_mul]
  have hC := Finset.card_filter_add_card_filter_not
    (s:=U) (fun xy : V×V => (commonNeighbors A xy.1 xy.2).card≤1)
  change (lowNoncross A S).card+Hi.card=U.card at hC
  have he := congrArg (fun x:ℕ => (x:ℝ)) hC
  push_cast at he
  rw [show (U.card:ℝ)=(noncrossOrdered S).card by rfl,noncrossOrdered_card] at he
  nlinarith [sq_nonneg ((S.card:ℝ)-(Fintype.card V:ℝ)/2)]

omit [Fintype V] in
theorem sym2_image_card_half (T : Finset (V×V)) :
    T.card≤2*(T.image Sym2.mk.uncurry).card := by
  classical
  have h (e : Sym2 V) (he : e∈T.image Sym2.mk.uncurry) :
      (T.filter (fun v => Sym2.mk.uncurry v=e)).card≤2 := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    have hs : T.filter (fun v => Sym2.mk.uncurry v=Sym2.mk.uncurry x) ⊆ {x,x.swap} := by
      intro y hy
      exact Finset.mem_insert.mpr ((Sym2.mk_eq_mk_iff.mp (Finset.mem_filter.mp hy).2).imp id Finset.mem_singleton.mpr)
    refine (Finset.card_le_card hs).trans ?_
    exact (Finset.card_insert_le _ _).trans (by simp)
  calc
    _ = ∑ e∈T.image Sym2.mk.uncurry, (T.filter (fun v => Sym2.mk.uncurry v=e)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      exact (Finset.filter_true_of_mem (fun x hx => Finset.mem_image_of_mem _ hx)).symm
    _ ≤ ∑ _ ∈ T.image Sym2.mk.uncurry, 2 := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

noncomputable def zeroNoncrossSites (A : V→V→Bool) (S : Finset V) : Finset (Sym2 V) :=
  ((noncrossOrdered S).filter fun xy => (commonNeighbors A xy.1 xy.2).card=0).image Sym2.mk.uncurry

noncomputable def oneNoncrossSites (A : V→V→Bool) (S : Finset V) : Finset (Sym2 V) :=
  ((noncrossOrdered S).filter fun xy => (commonNeighbors A xy.1 xy.2).card=1).image Sym2.mk.uncurry

theorem noncross_zero_or_one_many (A : V→V→Bool) (S : Finset V) (d : ℝ)
    (hD : ∀ x, degreeReal A x≤d) (hSym : ∀ x y,A x y=A y x)
    (hscale : d^2≤(3/5:ℝ)*Fintype.card V) (hN : 10≤Fintype.card V) :
    (Fintype.card V:ℝ)^2/40≤(zeroNoncrossSites A S).card ∨
      (Fintype.card V:ℝ)^2/40≤(oneNoncrossSites A S).card := by
  let X := (noncrossOrdered S).filter (fun xy => (commonNeighbors A xy.1 xy.2).card=0)
  let Y := (noncrossOrdered S).filter (fun xy => (commonNeighbors A xy.1 xy.2).card=1)
  have hxy : lowNoncross A S = X∪Y := by
    ext xy
    simp only [lowNoncross,X,Y,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h1,h2⟩
      rcases (show (commonNeighbors A xy.1 xy.2).card=0 ∨ (commonNeighbors A xy.1 xy.2).card=1 by omega) with h|h
      · exact Or.inl ⟨h1,h⟩
      · exact Or.inr ⟨h1,h⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> exact ⟨h1,by omega⟩
  have hX := sym2_image_card_half X
  have hY := sym2_image_card_half Y
  change X.card≤2*(zeroNoncrossSites A S).card at hX
  change Y.card≤2*(oneNoncrossSites A S).card at hY
  have hZ := lowNoncross_card A S d hD hSym hscale
  rw [hxy] at hZ
  have hU := Finset.card_union_le X Y
  have hU' : ((X∪Y).card:ℝ)≤(X.card:ℝ)+Y.card := by exact_mod_cast hU
  have hX' : (X.card:ℝ)≤2*(zeroNoncrossSites A S).card := by exact_mod_cast hX
  have hY' : (Y.card:ℝ)≤2*(oneNoncrossSites A S).card := by exact_mod_cast hY
  have hN' : (10:ℝ)≤Fintype.card V := by exact_mod_cast hN
  have hh := mul_nonneg (sub_nonneg.mpr hN') (show (0:ℝ)≤Fintype.card V by positivity)
  by_cases h₀ : (Fintype.card V:ℝ)^2/40≤(zeroNoncrossSites A S).card
  · exact Or.inl h₀
  · apply Or.inr
    push Not at h₀
    nlinarith

end JSP960.BookPrivateCavity.SameM.Reservoir

