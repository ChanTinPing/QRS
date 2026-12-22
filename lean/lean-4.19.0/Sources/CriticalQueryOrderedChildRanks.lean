module

public import CriticalQueryTrueCountFactor
public import CriticalQueryRawMultiMarkBound
@[expose] public section

/-! Exact rank marginals in a uniformly ordered batch. A single child
uses one uniform fresh label; two *different* child ranks use an
ordered pair of distinct labels, not a pair sampled with replacement. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

def uniformFinite (X : Type*) [Fintype X] [Nonempty X] : FiniteLaw X where
  mass := fun _=>1/(Fintype.card X:ℝ)
  nonneg := fun _=>by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    field_simp [show (Fintype.card X:ℝ)≠0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

theorem uniform_map_from_fibre_permutations
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq Y]
    (f : X→Y) (hPerm : ∀ a b : Y,∃ e : X≃X,∀ x,f (e x)=b ↔ f x=a) :
    mapLaw (uniformFinite X) f=uniformFinite Y := by
  classical
  let P := mapLaw (uniformFinite X) f
  have hMass (a b : Y) : P.mass a=P.mass b := by
    obtain ⟨e,he⟩ := hPerm a b
    change (∑ x,if f x=a then 1/(Fintype.card X:ℝ) else 0)=
      ∑ x,if f x=b then 1/(Fintype.card X:ℝ) else 0
    rw [←Equiv.sum_comp e (fun x=>if f x=b then 1/(Fintype.card X:ℝ) else 0)]
    exact sum_congr rfl fun x _=>by
      by_cases hx : f x=a
      · simp [hx,(he x).mpr hx]
      · have hy : ¬f (e x)=b := fun hz=>hx ((he x).mp hz)
        rw [ite_eq_right hx,ite_eq_right hy]
  apply eqLaw_of_mass
  funext a
  change P.mass a=1/(Fintype.card Y:ℝ)
  have h : (Fintype.card Y:ℝ)*P.mass a=1 := by
    rw [←nsmul_eq_mul,←card_univ,←sum_const]
    exact (sum_congr rfl (fun y _=>hMass a y)).trans P.total
  exact (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr (by rwa [mul_comm])

def permuteOrderedLabels {I U : Type*} (e : U≃U) : (I↪U)≃(I↪U) where
  toFun g := g.trans e.toEmbedding
  invFun g := g.trans e.symm.toEmbedding
  left_inv g := by ext i; exact e.symm_apply_apply _
  right_inv g := by ext i; exact e.apply_symm_apply _

theorem uniform_ordered_child_one
    {I U : Type*} [Fintype I] [Fintype U] [Fintype (I↪U)] [Nonempty (I↪U)]
    [Nonempty U] [DecidableEq U] (i : I) :
    mapLaw (uniformFinite (I↪U)) (fun g=>g i)=uniformFinite U := by
  apply uniform_map_from_fibre_permutations
  intro a b
  let e := Equiv.swap a b
  refine ⟨permuteOrderedLabels e,fun g=>?_⟩
  change e (g i)=b ↔ g i=a
  rw [←show e a=b from Equiv.swap_apply_left a b]
  exact e.injective.eq_iff

def OrderedDistinct (U : Type*) := {p : U×U // p.1≠p.2}

theorem swap_two_distinct_labels {U : Type*} [DecidableEq U] (a b : OrderedDistinct U) :
    ∃ e : U≃U,e a.val.1=b.val.1 ∧ e a.val.2=b.val.2 := by
  let S := Equiv.swap a.val.1 b.val.1
  have hS : S a.val.1=b.val.1 := Equiv.swap_apply_left _ _
  have hn : S a.val.2≠b.val.1 := fun he=>a.property (S.injective (hS.trans he.symm))
  let T := Equiv.swap (S a.val.2) b.val.2
  refine ⟨S.trans T,?_,Equiv.swap_apply_left _ _⟩
  change T (S a.val.1)=b.val.1
  rw [hS]
  exact Equiv.swap_apply_of_ne_of_ne hn.symm b.property

def orderedReadPair {I U : Type*} (i j : I) (h : i≠j) (g : I↪U) : OrderedDistinct U :=
  ⟨(g i,g j),fun hEq=>h (g.injective hEq)⟩

theorem uniform_ordered_child_pair
    {I U : Type*} [Fintype I] [Fintype U] [Fintype (I↪U)] [Nonempty (I↪U)]
    [DecidableEq U] [Fintype (OrderedDistinct U)] [Nonempty (OrderedDistinct U)] [DecidableEq (OrderedDistinct U)]
    (i j : I) (h : i≠j) :
    mapLaw (uniformFinite (I↪U)) (orderedReadPair i j h)=uniformFinite (OrderedDistinct U) := by
  apply uniform_map_from_fibre_permutations
  intro a b
  obtain ⟨e,h1,h2⟩ := swap_two_distinct_labels a b
  refine ⟨permuteOrderedLabels e,fun g=>?_⟩
  constructor
  · intro he
    apply Subtype.ext
    apply Prod.ext
    · have hx : e (g i)=b.val.1 := congrArg (fun z : OrderedDistinct U=>z.val.1) he
      exact e.injective (hx.trans h1.symm)
    · have hx : e (g j)=b.val.2 := congrArg (fun z : OrderedDistinct U=>z.val.2) he
      exact e.injective (hx.trans h2.symm)
  · intro he
    have hi : g i=a.val.1 := congrArg (fun z : OrderedDistinct U=>z.val.1) he
    have hj : g j=a.val.2 := congrArg (fun z : OrderedDistinct U=>z.val.2) he
    apply Subtype.ext
    apply Prod.ext
    · change e (g i)=b.val.1
      rw [hi,h1]
    · change e (g j)=b.val.2
      rw [hj,h2]

theorem card_ordered_distinct {U : Type*} [Fintype U] [DecidableEq U] [Fintype (OrderedDistinct U)] :
    Fintype.card (OrderedDistinct U)=Fintype.card U*(Fintype.card U-1) := by
  let S := (univ : Finset U).offDiag
  let e : OrderedDistinct U≃↥S := {
    toFun := fun z=>⟨z.val,mem_offDiag.mpr ⟨mem_univ _,mem_univ _,z.property⟩⟩
    invFun := fun z=>⟨z.val,(mem_offDiag.mp z.property).2.2⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  unfold S
  rw [offDiag_card,card_univ,Nat.mul_sub_left_distrib,mul_one]

theorem uniform_finite_event_card {U : Type*} [Fintype U] [Nonempty U]
    (e : U→Prop) [DecidablePred e] :
    probability (uniformFinite U) e=(((univ : Finset U).filter e).card:ℝ)/Fintype.card U := by
  unfold probability
  have hh : (∑ x,@ite ℝ (e x) (Classical.propDecidable _) ((uniformFinite U).mass x) 0)=
      ∑ x∈(univ : Finset U).filter e,(uniformFinite U).mass x := by
    rw [sum_filter]
    exact sum_congr rfl fun z _=>by
      by_cases h : e z
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h]
  rw [hh]
  simp only [uniformFinite,sum_const,nsmul_eq_mul]
  ring

#print axioms uniform_ordered_child_one
#print axioms uniform_ordered_child_pair
end
end JSP960.CriticalQuery.Predictable
