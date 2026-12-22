module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingActualVariance
public import CriticalQueryTrueResidualForestActualHoleMoment
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

def uniformThreeRoster (g : Graph) : Finset (Finset Edge) := g.toFinset.powersetCard 3

def uniformThreeDelete (g : Graph) (s : Finset Edge) : Graph := g.filter (fun x=>decide (x∉s))

theorem uniform_three_delete_set (g : Graph) (s : Finset Edge) :
    (uniformThreeDelete g s).toFinset=g.toFinset\s := by
  ext e
  simp [uniformThreeDelete]

theorem uniform_three_delete_nodup (g : Graph) (s : Finset Edge) (h : g.Nodup) :
    (uniformThreeDelete g s).Nodup := h.filter _

theorem uniform_three_delete_length (g : Graph) (s : Finset Edge) (h : g.Nodup)
    (hs : s∈uniformThreeRoster g) : (uniformThreeDelete g s).length=g.length-3 := by
  rw [←List.toFinset_card_of_nodup (uniform_three_delete_nodup g s h),uniform_three_delete_set,
    card_sdiff_of_subset (mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2,List.toFinset_card_of_nodup h]

theorem uniform_three_seed_survival_fibre (g : Graph) (F : Finset Edge) (hF : F⊆g.toFinset) :
    (uniformThreeRoster g).filter (fun s=>F⊆(uniformThreeDelete g s).toFinset)=
      (g.toFinset\F).powersetCard 3 := by
  ext s
  simp only [mem_filter,uniformThreeRoster,mem_powersetCard,uniform_three_delete_set]
  constructor
  · rintro ⟨⟨hG,hS⟩,hA⟩
    refine ⟨fun e he=>mem_sdiff.mpr ⟨hG he,fun h=> (mem_sdiff.mp (hA h)).2 he⟩,hS⟩
  · rintro ⟨hD,hS⟩
    exact ⟨⟨fun e he=>(mem_sdiff.mp (hD he)).1,hS⟩,
      fun e he=>mem_sdiff.mpr ⟨hF he,fun hs=>(mem_sdiff.mp (hD hs)).2 he⟩⟩

theorem uniform_three_seed_survival_exact (g : Graph) (F : Finset Edge) (hF : F⊆g.toFinset) :
    ((↑((uniformThreeRoster g).filter (fun s=>F⊆(uniformThreeDelete g s).toFinset)).card:ℝ)/
      (uniformThreeRoster g).card)=
      (((g.toFinset.card-F.card).choose 3):ℝ)/(g.toFinset.card.choose 3:ℝ) := by
  rw [uniform_three_seed_survival_fibre g F hF,uniformThreeRoster,
    card_powersetCard,card_powersetCard,card_sdiff_of_subset hF]

theorem uniform_three_seed_hit_fibre (g : Graph) (e : Edge) (he : e∈g.toFinset) :
    ((uniformThreeRoster g).filter (fun s=>e∈s)).card=(g.toFinset.card-1).choose 2 := by
  classical
  let E := g.toFinset
  let P := (E.erase e).powersetCard 2
  let Q := (uniformThreeRoster g).filter (fun s=>e∈s)
  have hMap (s : Finset Edge) (hs : s∈Q) : s.erase e∈P := by
    obtain ⟨⟨hSub,hC⟩,hI⟩ := and_congr_left' (mem_powersetCard : s∈E.powersetCard 3↔_) |>.mp (mem_filter.mp hs)
    apply mem_powersetCard.mpr
    refine ⟨fun x hx=>mem_erase.mpr ⟨(mem_erase.mp hx).1,hSub (mem_of_mem_erase hx)⟩,?_⟩
    rw [card_erase_of_mem hI,hC]
  have hInv (s : Finset Edge) (hs : s∈P) : insert e s∈Q := by
    obtain ⟨hSub,hC⟩ := mem_powersetCard.mp hs
    have hn : e∉s := fun h=>(mem_erase.mp (hSub h)).1 rfl
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,mem_insert_self _ _⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact he
      · exact mem_of_mem_erase (hSub hx)
    · rw [card_insert_of_notMem hn,hC]
  have hC : Q.card=P.card := by
    apply card_bij (fun s _=>s.erase e) hMap
    · intro a ha b hb hab
      have haE := (mem_filter.mp ha).2
      have hbE := (mem_filter.mp hb).2
      rw [←insert_erase haE,←insert_erase hbE,hab]
    · intro b hb
      have hn : e∉b := fun h=>(mem_erase.mp ((mem_powersetCard.mp hb).1 h)).1 rfl
      exact ⟨insert e b,hInv b hb,erase_insert hn⟩
  change Q.card=_
  rw [hC,card_powersetCard,card_erase_of_mem he]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
