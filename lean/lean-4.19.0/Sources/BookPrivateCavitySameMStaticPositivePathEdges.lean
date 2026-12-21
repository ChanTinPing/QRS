module


public import BookPrivateCavitySameMStaticPositivePathRank
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

def orientPositiveEdge {V : Type*} (rank : V→ℕ) (e : V×V) : V×V :=
  if rank e.1<rank e.2 then e else (e.2,e.1)

theorem orientPositiveEdge_eq_cases {V : Type*} (rank : V→ℕ) {e f : V×V}
    (h : orientPositiveEdge rank e=orientPositiveEdge rank f) : e=f ∨ e=(f.2,f.1) := by
  unfold orientPositiveEdge at h
  split at h <;> split at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

theorem orientPositiveEdge_order {V : Type*} (rank : V→ℕ) (hRank : Function.Injective rank)
    {e : V×V} (he : e.1≠e.2) (f : V×V) (hf : f=orientPositiveEdge rank e) : rank f.1<rank f.2 := by
  subst f
  unfold orientPositiveEdge
  split
  · assumption
  · rename_i h
    change rank e.2<rank e.1
    have hn : rank e.1≠rank e.2 := fun he' => he (hRank he')
    omega

theorem orientPositiveEdge_adj {V : Type*} (rank : V→ℕ) (A : V→V→Prop)
    (hSym : ∀ x y,A x y→A y x) {e : V×V} (he : A e.1 e.2) (f : V×V) (hf : f=orientPositiveEdge rank e) : A f.1 f.2 := by
  subst f
  unfold orientPositiveEdge
  split
  · exact he
  · exact hSym _ _ he

def rawPositivePathEdge {L : ℕ} : (Fin L⊕Fin (L+1))→(Bool⊕Fin (L+1))×(Bool⊕Fin (L+1))
  | .inl i => (.inr i.castSucc,.inr i.succ)
  | .inr i => (.inl (alternatingPathSide i),.inr i)

theorem rawPositivePathEdge_adj {L : ℕ} (i : Fin L⊕Fin (L+1)) :
    positivePathTemplateAdj (rawPositivePathEdge i).1 (rawPositivePathEdge i).2 := by
  cases i with
  | inl i => exact Or.inl rfl
  | inr i => rfl

theorem rawPositivePathEdge_injective {L : ℕ} :
    Function.Injective (@rawPositivePathEdge L) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h' := Sum.inr.inj (congrArg Prod.fst h)
      exact congrArg Sum.inl (Fin.ext (congrArg (fun i : Fin (L+1)=>i.val) h'))
    | inr y =>
      exact False.elim (Sum.noConfusion (congrArg Prod.fst h))
  | inr x =>
    cases y with
    | inl y =>
      exact False.elim (Sum.noConfusion (congrArg Prod.fst h))
    | inr y => exact congrArg Sum.inr (Sum.inr.inj (congrArg Prod.snd h))

theorem rawPositivePathEdge_no_reverse {L : ℕ} (x y : Fin L⊕Fin (L+1)) :
    rawPositivePathEdge x≠((rawPositivePathEdge y).2,(rawPositivePathEdge y).1) := by
  intro h
  cases x with
  | inr x => cases y <;> exact Sum.noConfusion (congrArg Prod.fst h)
  | inl x =>
    cases y with
    | inr y => exact Sum.noConfusion (congrArg Prod.snd h)
    | inl y =>
      have hx := congrArg Fin.val (Sum.inr.inj (congrArg Prod.fst h))
      have hy := congrArg Fin.val (Sum.inr.inj (congrArg Prod.snd h))
      change x.val=y.val+1 at hx
      change x.val+1=y.val at hy
      omega

noncomputable def orientedPositivePathEdges {L : ℕ} (a : Bool⊕Fin (L+1)) :
    Finset ((Bool⊕Fin (L+1))×(Bool⊕Fin (L+1))) := by
  classical
  exact Finset.univ.image (fun i=>orientPositiveEdge (positivePathRank a) (rawPositivePathEdge i))

theorem orientedPositivePathEdges_card {L : ℕ} (a : Bool⊕Fin (L+1)) :
    (orientedPositivePathEdges a).card=2*L+1 := by
  classical
  unfold orientedPositivePathEdges
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_sum]
    omega
  · intro x y h
    rcases orientPositiveEdge_eq_cases _ h with h|h
    · exact rawPositivePathEdge_injective h
    · exact False.elim (rawPositivePathEdge_no_reverse x y h)

theorem positivePathAdj_sym {L : ℕ} (x y : Bool⊕Fin (L+1)) :
    positivePathTemplateAdj x y→positivePathTemplateAdj y x := by
  cases x <;> cases y
  · exact id
  · exact id
  · exact id
  · exact Or.symm

theorem orientedPositivePathEdges_member {L : ℕ} (a : Bool⊕Fin (L+1)) (e : (Bool⊕Fin (L+1))×(Bool⊕Fin (L+1)))
    (he : e∈orientedPositivePathEdges a) :
    positivePathTemplateAdj e.1 e.2 ∧ positivePathRank a e.1<positivePathRank a e.2 := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
  have hn : (rawPositivePathEdge i).1≠(rawPositivePathEdge i).2 := by
    intro h
    exact rawPositivePathEdge_no_reverse i i (Prod.ext h h.symm)
  exact ⟨orientPositiveEdge_adj _ _ positivePathAdj_sym (rawPositivePathEdge_adj i) _ hi.symm,
    orientPositiveEdge_order _ (positivePathRank_injective a) hn _ hi.symm⟩

theorem orientedPositivePathEdges_indeg {L : ℕ} (a v : Bool⊕Fin (L+1)) :
    ((orientedPositivePathEdges a).filter (fun e=>e.2=v)).card≤2 := by
  classical
  let E := (Finset.univ : Finset (Bool⊕Fin (L+1))).filter
    (fun x=>positivePathTemplateAdj x v ∧ positivePathRank a x<positivePathRank a v)
  refine (Finset.card_le_card_of_injOn (t:=E) Prod.fst ?_ ?_).trans (positivePathRank_earlier_card a v)
  · intro e he
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp he
    have he' := orientedPositivePathEdges_member a e hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh ▸ he'⟩
  · intro x hx y hy h
    exact Prod.ext h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

end JSP960.BookPrivateCavity.SameM

