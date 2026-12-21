module

public import CriticalQueryTrueResidualForestChordAutoWitness
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A canonical injective coordinate representation of an m-chord
witness. Equal coordinate maps determine equal original chord sets. -/
def forestChordWitnessOrd (m : ℕ) (F : Finset (V×V)) (hm : F.card=m) :
    Fin m≃↥F :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe F).trans hm)).symm

def forestChordWitnessSlots (m : ℕ) (F : Finset (V×V)) (hm : F.card=m) :
    Fin m×Bool→V :=
  fun s=>forestPairSlots Prod.fst Prod.snd ((forestChordWitnessOrd m F hm) s.1).val s.2

omit [DecidableEq V] in
theorem forest_chord_witness_slots_inj (m : ℕ) (F R : Finset (V×V))
    (hf : F.card=m) (hr : R.card=m)
    (h : forestChordWitnessSlots m F hf=forestChordWitnessSlots m R hr) : F=R := by
  classical
  have hPair (i : Fin m) : ((forestChordWitnessOrd m F hf) i).val=((forestChordWitnessOrd m R hr) i).val := by
    apply Prod.ext
    · exact congrFun h (i,false)
    · exact congrFun h (i,true)
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi⟩:=(forestChordWitnessOrd m F hf).surjective ⟨e,he⟩
    rw [←show ((forestChordWitnessOrd m F hf) i).val=e from congrArg Subtype.val hi,hPair]
    exact ((forestChordWitnessOrd m R hr) i).2
  · intro e he
    obtain ⟨i,hi⟩:=(forestChordWitnessOrd m R hr).surjective ⟨e,he⟩
    rw [←show ((forestChordWitnessOrd m R hr) i).val=e from congrArg Subtype.val hi,←hPair]
    exact ((forestChordWitnessOrd m F hf) i).2

theorem forest_chord_witness_slots_endpoint (m : ℕ) (F : Finset (V×V)) (hm : F.card=m)
    (x : V) :
    x∈(F.image Prod.fst∪F.image Prod.snd) ↔ ∃ q,forestChordWitnessSlots m F hm q=x := by
  classical
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨e,he,hx⟩:=mem_image.mp h
      obtain ⟨i,hi⟩:=(forestChordWitnessOrd m F hm).surjective ⟨e,he⟩
      exact ⟨(i,false),(congrArg (fun p : F=>p.val.1) hi).trans hx⟩
    · obtain ⟨e,he,hx⟩:=mem_image.mp h
      obtain ⟨i,hi⟩:=(forestChordWitnessOrd m F hm).surjective ⟨e,he⟩
      exact ⟨(i,true),(congrArg (fun p : F=>p.val.2) hi).trans hx⟩
  · rintro ⟨⟨i,s⟩,rfl⟩
    cases s
    · exact mem_union_left _ (mem_image_of_mem _ ((forestChordWitnessOrd m F hm) i).2)
    · exact mem_union_right _ (mem_image_of_mem _ ((forestChordWitnessOrd m F hm) i).2)

theorem forest_chord_active_roots_eq_slots_image (m : ℕ) (F : Finset (V×V)) (hm : F.card=m)
    (key : V→V) :
    forestChordActiveRoots F key = (univ : Finset (Fin m×Bool)).image (key ∘ forestChordWitnessSlots m F hm) := by
  classical
  ext v
  unfold forestChordActiveRoots
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨e,he,heq⟩:=mem_image.mp h
      obtain ⟨s,hs⟩:=(forest_chord_witness_slots_endpoint m F hm e.1).mp
        (mem_union_left _ (mem_image_of_mem _ he))
      exact mem_image.mpr ⟨s,mem_univ _,(congrArg key hs).trans heq⟩
    · obtain ⟨e,he,heq⟩:=mem_image.mp h
      obtain ⟨s,hs⟩:=(forest_chord_witness_slots_endpoint m F hm e.2).mp
        (mem_union_right _ (mem_image_of_mem _ he))
      exact mem_image.mpr ⟨s,mem_univ _,(congrArg key hs).trans heq⟩
  · rintro h
    obtain ⟨⟨i,s⟩,_,rfl⟩:=mem_image.mp h
    cases s
    · exact mem_union_left _ (mem_image_of_mem _ ((forestChordWitnessOrd m F hm) i).2)
    · exact mem_union_right _ (mem_image_of_mem _ ((forestChordWitnessOrd m F hm) i).2)
end
end JSP960.CriticalQuery.FixedSample
