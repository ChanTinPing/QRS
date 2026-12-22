module

public import BookPrivateCavitySameMReservoirNoncrossAvailability
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def fullHostSite (A : V→V→Bool) (sym : ∀x y,A x y=A y x) : Sym2 V→Bool :=
  Sym2.lift ⟨A,sym⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem fullHostSite_mk (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (x y : V) :
    fullHostSite A sym (Sym2.mk.uncurry (x,y))=A x y := rfl

structure UniqueLegData (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (e : Sym2 V) where
  x : V
  y : V
  w : V
  pair_eq : e = Sym2.mk.uncurry (x,y)
  xy : x≠y
  xw : A x w=true
  yw : A y w=true
  unique : ∀ z, A x z=true → A y z=true → z=w

noncomputable def uniqueLegData (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (e : {e // e∈oneNoncrossSites A T}) : UniqueLegData A sym e.1 := by
  classical
  have h : ∃ xy : V×V, xy∈noncrossOrdered T ∧ (commonNeighbors A xy.1 xy.2).card=1 ∧
      Sym2.mk.uncurry xy=e.1 := by
    obtain ⟨xy,hxy,he⟩ := Finset.mem_image.mp e.2
    have ⟨ha,hb⟩ := Finset.mem_filter.mp hxy
    exact ⟨xy,ha,hb,he⟩
  let xy := Classical.choose h
  obtain ⟨hxy,hN,he⟩ := Classical.choose_spec h
  have h1 := Finset.card_eq_one.mp hN
  let w := Classical.choose h1
  have hw := Classical.choose_spec h1
  have hW : w∈ commonNeighbors A xy.1 xy.2 := by rw [hw]; exact Finset.mem_singleton.mpr rfl
  exact ⟨xy.1,xy.2,w,he.symm,(Finset.mem_filter.mp hxy).2,
    (Finset.mem_filter.mp hW).2.1,(Finset.mem_filter.mp hW).2.2,
    fun z hz hz' => by
      have hZ : z∈commonNeighbors A xy.1 xy.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hz'⟩
      rwa [hw,Finset.mem_singleton] at hZ⟩

omit [Fintype V] [DecidableEq V] in
theorem unique_pair_not_fullHost (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    {e : Sym2 V} (r : UniqueLegData A sym e) :
    fullHostSite A sym e ≠ true := by
  rw [r.pair_eq,fullHostSite_mk]
  exact fun hh => hTri r.x r.y r.w hh r.xw r.yw

noncomputable def uniqueLeg (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (e : {e // e∈oneNoncrossSites A T}) : {f : Sym2 V // fullHostSite A sym f=true} :=
  let r := uniqueLegData A sym T e
  ⟨Sym2.mk.uncurry (r.x,r.w),r.xw⟩

theorem unique_leg_load (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (d : ℝ) (hD : ∀x,degreeReal A x≤d) (f : {f : Sym2 V // fullHostSite A sym f=true}) :
    legLoad (Finset.univ : Finset {e // e∈oneNoncrossSites A T}) (uniqueLeg A sym T) f≤2*d := by
  classical
  let U := (Finset.univ : Finset {e // e∈oneNoncrossSites A T}).filter (fun e => uniqueLeg A sym T e=f)
  have hf : ∃ u v, f.1=Sym2.mk.uncurry (u,v) := Sym2.inductionOn f.1 (fun u v => ⟨u,v,rfl⟩)
  obtain ⟨u,v,he⟩ := hf
  let R := ((fullNeighbors A u).image (fun y => Sym2.mk.uncurry (v,y))) ∪
      ((fullNeighbors A v).image (fun y => Sym2.mk.uncurry (u,y)))
  have hMap : U.image Subtype.val ⊆ R := by
    intro xy hxy
    obtain ⟨e,hU,rfl⟩ := Finset.mem_image.mp hxy
    let r := uniqueLegData A sym T e
    have hleg := congrArg Subtype.val (Finset.mem_filter.mp hU).2
    change Sym2.mk.uncurry (r.x,r.w)=f.1 at hleg
    rw [he] at hleg
    rcases Sym2.mk_eq_mk_iff.mp hleg with h|h
    · have hx : r.x=u := congrArg Prod.fst h
      have hw : r.w=v := congrArg Prod.snd h
      have hh : A v r.y=true := by rw [←hw,←sym r.y r.w]; exact r.yw
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨r.y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        by exact ((congrArg (fun x => Sym2.mk.uncurry (x,r.y)) hx).symm.trans r.pair_eq.symm)⟩
    · have hx : r.x=v := congrArg Prod.fst h
      have hw : r.w=u := congrArg Prod.snd h
      have hh : A u r.y=true := by rw [←hw,←sym r.y r.w]; exact r.yw
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨r.y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        by exact ((congrArg (fun x => Sym2.mk.uncurry (x,r.y)) hx).symm.trans r.pair_eq.symm)⟩
  have hCard : U.card≤(fullNeighbors A u).card+(fullNeighbors A v).card := by
    calc
      _ = (U.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ R.card := Finset.card_le_card hMap
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hReal : (U.card:ℝ)≤degreeReal A u+degreeReal A v := by unfold degreeReal; exact_mod_cast hCard
  change (U.card:ℝ)≤2*d
  linarith [hD u,hD v]

noncomputable def oneNoncrossTest (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V) :
    Finset {e : Sym2 V // ¬fullHostSite A sym e=true} :=
  (oneNoncrossSites A T).subtype (fun e => ¬fullHostSite A sym e=true)

theorem oneNoncrossTest_card (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (oneNoncrossTest A sym T).card=(oneNoncrossSites A T).card := by
  unfold oneNoncrossTest
  rw [Finset.card_subtype]
  congr 1
  exact Finset.filter_true_of_mem fun e he => unique_pair_not_fullHost A sym hTri
    (uniqueLegData A sym T ⟨e,he⟩)

noncomputable def physicalLeg (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (fallback : {f : Sym2 V // fullHostSite A sym f=true})
    (e : {e : Sym2 V // ¬fullHostSite A sym e=true}) :
    {f : Sym2 V // fullHostSite A sym f=true} :=
  if h : e.1∈oneNoncrossSites A T then uniqueLeg A sym T ⟨e.1,h⟩ else fallback

theorem physical_leg_load (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (d : ℝ) (hD : ∀x,degreeReal A x≤d) (fallback f : {f : Sym2 V // fullHostSite A sym f=true}) :
    legLoad (oneNoncrossTest A sym T) (physicalLeg A sym T fallback) f≤2*d := by
  classical
  let U := (oneNoncrossTest A sym T).filter (fun e => physicalLeg A sym T fallback e=f)
  let R := (Finset.univ : Finset {e // e∈oneNoncrossSites A T}).filter (fun e => uniqueLeg A sym T e=f)
  let map (e : U) : {x // x∈R} := by
    have hu := Finset.mem_filter.mp e.2
    have he := Finset.mem_subtype.mp hu.1
    refine ⟨⟨e.1.1,he⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simpa [physicalLeg,he] using hu.2
  have hinj : Function.Injective map := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun e : {x // x∈R} => e.1.1) h))
  have hh := Fintype.card_le_of_injective map hinj
  simp only [Fintype.card_coe] at hh
  have hc : (U.card:ℝ)≤R.card := by exact_mod_cast hh
  exact hc.trans (unique_leg_load A sym T d hD f)

end JSP960.BookPrivateCavity.SameM.Reservoir

