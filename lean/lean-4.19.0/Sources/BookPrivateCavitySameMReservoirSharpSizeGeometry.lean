module

public import BookPrivateCavitySameMReservoirFourierInput
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def blockedFullSites (A : V→V→Bool) : Finset (Sym2 V) :=
  (allOffDiagonal : Finset (Sym2 V)).filter (fun e => ∃ z, A (physicalU e) z=true ∧ A (physicalV e) z=true)

noncomputable def freeFullSites (A : V→V→Bool) : Finset (Sym2 V) :=
  (allOffDiagonal : Finset (Sym2 V)).filter (fun e => ¬∃ z, A (physicalU e) z=true ∧ A (physicalV e) z=true)

theorem freeFull_compatible (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (freeFullSites A).filter (fun e=>b e=true) ⊆ physicalReservoir A sym b := by
  intro e h
  have he := physicalEndpoints_spec e
  have ⟨hF,hB⟩ := Finset.mem_filter.mp h
  have ⟨hA,hZ⟩ := Finset.mem_filter.mp hF
  have hne : physicalU e≠physicalV e := by
    intro hh
    have hD : ¬e.IsDiag := (Finset.mem_filter.mp hA).2
    exact hD (he ▸ Sym2.mk_isDiag_iff.mpr hh)
  have hw (z : V) (h1 : frozenHost A sym b (physicalU e) z=true)
      (h2 : frozenHost A sym b (physicalV e) z=true) : False :=
    hZ ⟨z,(frozenHost_sub A sym b h1).1,(frozenHost_sub A sym b h2).1⟩
  suffices hE : Sym2.mk.uncurry (physicalU e,physicalV e)∈physicalReservoir A sym b by
    convert hE using 1
    exact he.symm
  exact (physical_available_mk_iff A sym b _ _ hTri).mpr
    ⟨hne,he.symm ▸ hB,fun ⟨z,h1,h2⟩ => hw z h1 h2⟩

noncomputable def blocked_witness (A : V→V→Bool) (e : {e // e∈blockedFullSites A}) : V :=
  Classical.choose (Finset.mem_filter.mp e.2).2

theorem blocked_witness_edges (A : V→V→Bool) (e : {e // e∈blockedFullSites A}) :
    A (physicalU e.1) (blocked_witness A e)=true ∧ A (physicalV e.1) (blocked_witness A e)=true :=
  Classical.choose_spec (Finset.mem_filter.mp e.2).2

theorem blocked_not_host (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (e : {e // e∈blockedFullSites A}) : ¬ fullHostSite A sym e.1=true := by
  intro h
  have h' : A (physicalU e.1) (physicalV e.1)=true := by
    have he := physicalEndpoints_spec e.1
    change Sym2.mk.uncurry (physicalU e.1,physicalV e.1)=e.1 at he
    rw [←fullHostSite_mk A sym,he]
    exact h
  obtain ⟨h1,h2⟩ := blocked_witness_edges A e
  exact hTri _ _ _ h' h1 h2

noncomputable def blockedTest (A : V→V→Bool) (sym : ∀x y,A x y=A y x) :
    Finset {e : Sym2 V // ¬fullHostSite A sym e=true} :=
  (blockedFullSites A).subtype (fun e => ¬fullHostSite A sym e=true)

theorem blockedTest_card (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (blockedTest A sym).card=(blockedFullSites A).card := by
  unfold blockedTest
  rw [Finset.card_subtype]
  congr 1
  exact Finset.filter_true_of_mem fun e he => blocked_not_host A sym hTri ⟨e,he⟩

noncomputable def blockedLegPair (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (e : {p // p∈blockedFullSites A}) :
    {f : Sym2 V // fullHostSite A sym f=true} × {f : Sym2 V // fullHostSite A sym f=true} :=
  (⟨Sym2.mk.uncurry (physicalU e.1,blocked_witness A e),(blocked_witness_edges A e).1⟩,
   ⟨Sym2.mk.uncurry (physicalV e.1,blocked_witness A e),(blocked_witness_edges A e).2⟩)

noncomputable def blockedReleased (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (x : {f : Sym2 V // fullHostSite A sym f=true}→Bool) :
    Finset {e : Sym2 V // ¬fullHostSite A sym e=true} :=
  (blockedTest A sym).filter (fun e =>
    ∃ h : e.1∈blockedFullSites A,
      x (blockedLegPair A sym ⟨e.1,h⟩).1=true ∨ x (blockedLegPair A sym ⟨e.1,h⟩).2=true)

theorem available_blocked_subset_released (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (physicalReservoir A sym b).filter (fun e=>e∈blockedFullSites A) ⊆
      (((blockedReleased A sym (fun x=>b x.1)).filter (fun (y : {e : Sym2 V // ¬fullHostSite A sym e=true}) => b y.1=true)).image Subtype.val) := by
  intro e h
  obtain ⟨hL,hB⟩ := Finset.mem_filter.mp h
  let t := (⟨e,hB⟩ : {e // e∈blockedFullSites A})
  let u := (⟨e,blocked_not_host A sym hTri t⟩ : {e : Sym2 V // ¬fullHostSite A sym e=true})
  have he := physicalEndpoints_spec e
  change Sym2.mk.uncurry (physicalU e,physicalV e)=e at he
  have hL' : Sym2.mk.uncurry (physicalU e,physicalV e)∈physicalReservoir A sym b := he.symm ▸ hL
  obtain ⟨_,hm,hFree⟩ := (physical_available_mk_iff A sym b (physicalU e) (physicalV e) hTri).mp hL'
  refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr hB,?_⟩,(show b e=true from he ▸ hm)⟩,rfl⟩
  refine ⟨hB,?_⟩
  have hh := blocked_witness_edges A t
  change b (Sym2.mk.uncurry (physicalU e,blocked_witness A t))=true ∨
    b (Sym2.mk.uncurry (physicalV e,blocked_witness A t))=true
  by_contra hn
  rw [not_or] at hn
  have h1 : frozenHost A sym b (physicalU e) (blocked_witness A t)=true := by
    change (A (physicalU e) (blocked_witness A t) && !b (Sym2.mk.uncurry (physicalU e,blocked_witness A t)))=true
    rw [show A (physicalU e) (blocked_witness A t)=true from hh.1,Bool.eq_false_iff.mpr hn.1]
    rfl
  have h2 : frozenHost A sym b (physicalV e) (blocked_witness A t)=true := by
    change (A (physicalV e) (blocked_witness A t) && !b (Sym2.mk.uncurry (physicalV e,blocked_witness A t)))=true
    rw [show A (physicalV e) (blocked_witness A t)=true from hh.2,Bool.eq_false_iff.mpr hn.2]
    rfl
  exact hFree ⟨_,h1,h2⟩

noncomputable def legAt (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (side : Bool)
    (e : {p // p∈blockedFullSites A}) : {f : Sym2 V // fullHostSite A sym f=true} :=
  if side then (blockedLegPair A sym e).1 else (blockedLegPair A sym e).2

theorem legAt_roots (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (side : Bool)
    (e : {p // p∈blockedFullSites A}) :
    ∃ x y : V, Sym2.mk.uncurry (x,y)=e.1 ∧
      (legAt A sym side e).1=Sym2.mk.uncurry (x,blocked_witness A e) ∧ A y (blocked_witness A e)=true := by
  have he := physicalEndpoints_spec e.1
  change Sym2.mk.uncurry (physicalU e.1,physicalV e.1)=e.1 at he
  cases side
  · exact ⟨physicalV e.1,physicalU e.1,Sym2.eq_swap.trans he,rfl,(blocked_witness_edges A e).1⟩
  · exact ⟨physicalU e.1,physicalV e.1,he,rfl,(blocked_witness_edges A e).2⟩

theorem blocked_legAt_load (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (side : Bool)
    (d : ℝ) (hD : ∀x,degreeReal A x≤d) (f : {f : Sym2 V // fullHostSite A sym f=true}) :
    legLoad (Finset.univ : Finset {e // e∈blockedFullSites A}) (legAt A sym side) f≤2*d := by
  let U := (Finset.univ : Finset {e // e∈blockedFullSites A}).filter (fun e => legAt A sym side e=f)
  have hf : ∃ u v, f.1=Sym2.mk.uncurry (u,v) := Sym2.inductionOn f.1 (fun u v => ⟨u,v,rfl⟩)
  obtain ⟨u,v,he⟩ := hf
  let R := binaryLegSites A u v
  have hMap : U.image Subtype.val ⊆ R := by
    intro xy hxy
    obtain ⟨e,hU,rfl⟩ := Finset.mem_image.mp hxy
    obtain ⟨x,y,hxy,hleg,hN⟩ := legAt_roots A sym side e
    have hh := congrArg Subtype.val (Finset.mem_filter.mp hU).2
    rw [hleg,he] at hh
    rcases Sym2.mk_eq_mk_iff.mp hh with h|h
    · have hx : x=u := congrArg Prod.fst h
      have hw : blocked_witness A e=v := congrArg Prod.snd h
      have hy : A v y=true := by rw [←hw,←sym y]; exact hN
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,
        ((congrArg (fun x => Sym2.mk.uncurry (x,y)) hx).symm.trans hxy)⟩
    · have hx : x=v := congrArg Prod.fst h
      have hw : blocked_witness A e=u := congrArg Prod.snd h
      have hy : A u y=true := by rw [←hw,←sym y]; exact hN
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,
        ((congrArg (fun x => Sym2.mk.uncurry (x,y)) hx).symm.trans hxy)⟩
  have hCard : U.card≤R.card := (Finset.card_image_of_injective _ Subtype.val_injective).ge.trans
    (Finset.card_le_card hMap)
  have hR : (U.card:ℝ)≤R.card := by exact_mod_cast hCard
  exact hR.trans (binaryLegSites_card A u v d hD)

theorem blocked_released_marked_count (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (x : {f : Sym2 V // fullHostSite A sym f=true}→Bool) (d : ℝ)
    (hD : ∀x,degreeReal A x≤d) :
    ((blockedReleased A sym x).card:ℝ) ≤ 4*d*((Finset.univ.filter (fun f => x f=true)).card:ℝ) := by
  let U := (Finset.univ : Finset {e // e∈blockedFullSites A})
  let H := (Finset.univ.filter (fun (f : {e : Sym2 V // fullHostSite A sym e=true}) => x f=true))
  let go (s : Bool) := U.filter (fun e => x (legAt A sym s e)=true)
  let lift (e : blockedReleased A sym x) : {e // e∈go true ∪ go false} := by
    have ⟨hS,hP⟩ := Finset.mem_filter.mp e.2
    have hE := Finset.mem_subtype.mp hS
    refine ⟨⟨e.1.1,hE⟩,?_⟩
    obtain ⟨he,h1|h2⟩ := hP
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩)
  have hil : Function.Injective lift := by
    intro a b he
    have hv (x : blockedReleased A sym x) : (lift x).1.1=x.1.1 := by
      dsimp [lift]
    exact Subtype.ext (Subtype.ext ((hv a).symm.trans ((congrArg (fun e : {e // e∈go true ∪ go false} => e.1.1) he).trans (hv b))))
  have h₀ := Fintype.card_le_of_injective lift hil
  simp only [Fintype.card_coe] at h₀
  have h₀' : ((blockedReleased A sym x).card:ℝ) ≤ (go true).card+(go false).card := by
    exact_mod_cast h₀.trans (Finset.card_union_le _ _)
  have hG (s : Bool) : ((go s).card:ℝ)≤2*d*(H.card:ℝ) := by
    have he : (go s).card = ∑ f∈H, (U.filter (fun e => legAt A sym s e=f)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp [go,H]
    rw [he,Nat.cast_sum]
    calc
      _ ≤ ∑ _∈H,2*d := Finset.sum_le_sum fun f _ => blocked_legAt_load A sym s d hD f
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  linarith [hG true,hG false]

end JSP960.BookPrivateCavity.SameM.Reservoir

