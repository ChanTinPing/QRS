module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatSchedule
public import BookPrivateCavitySameMStaticTrueDegreeGateHostReindexedPlan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

theorem degree_gate_repeat_schedule_mem (n q : ℕ) (F : Finset ℕ)
    (hq : q<n) (hF : F⊆Finset.range n) (j : ℕ) :
    j∈degreeGateRepeatSchedule n q F ↔ j<n := by
  simp only [degreeGateRepeatSchedule,List.mem_append,Finset.mem_sort,List.mem_singleton,
    Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert]
  constructor
  · rintro (h|rfl|⟨h,_⟩)
    · exact mem_range.mp (hF h)
    · exact hq
    · exact h
  · intro h
    by_cases hF : j∈F
    · exact Or.inl hF
    · by_cases hi : j=q
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr ⟨h,by simp [hi,hF]⟩)

theorem degree_gate_repeat_schedule_nodup (n q : ℕ) (F : Finset ℕ) (hq : q∉F) :
    (degreeGateRepeatSchedule n q F).Nodup := by
  unfold degreeGateRepeatSchedule
  refine List.nodup_append.mpr ⟨Finset.sort_nodup _ _,?_,?_⟩
  · apply List.nodup_cons.mpr
    exact ⟨by simp,Finset.sort_nodup _ _⟩
  · intro i hi j hj hij
    subst j
    have hF : i∈F := (Finset.mem_sort _).mp hi
    simp only [List.singleton_append,List.mem_cons,Finset.mem_sort,Finset.mem_sdiff,
      Finset.mem_range,Finset.mem_insert] at hj
    rcases hj with rfl|⟨_,h⟩
    · exact hq hF
    · exact h (Or.inr hF)

theorem degree_gate_repeat_schedule_pivot (n q : ℕ) (F : Finset ℕ) :
    (degreeGateRepeatSchedule n q F)[F.card]?=some q := by
  unfold degreeGateRepeatSchedule
  rw [List.getElem?_append_right (by simp),Finset.length_sort,Nat.sub_self]
  rfl

theorem degree_gate_repeat_schedule_replays (e : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (F : List ((ℕ×ℕ)×ℕ)) (q : ℕ) (R : Finset ℕ)
    (hF : ∀ i : Fin F.length,F[i.val].1=degreeGateHostPlanParent e P (F.take i.val))
    (hq : q < F.length) (hqR : q∉R) (hR : R⊆Finset.range F.length)
    (hO : ∀ i j b,P i=some (j,b)→ j < i)
    (hA : ∀ i∈R,∀ j b,P i=some (j,b)→j∈R)
    (hQ : ∀ j b,P q=some (j,b)→j∈R) :
    let Z := degreeGateRepeatSchedule F.length q R
    let W := degreeGateReindexTrace F Z
    degreeGateHostPlanReplay e (degreeGateReindexPlan P Z) (W.map Prod.snd)=W := by
  intro Z W
  have hMem i : i∈Z ↔ i<F.length := degree_gate_repeat_schedule_mem _ _ _ hq hR i
  apply degree_gate_reindex_plan_recognize e P F Z hF (fun j hj=>(hMem j).mp hj) hO
  · intro i hi j b hp
    exact (hMem j).mpr ((hO i j b hp).trans ((hMem i).mp hi))
  · exact fun i hi => degree_gate_repeat_schedule_chronological _ _ _ hqR P hO hA hQ i ((hMem i).mp hi)
  · exact degree_gate_repeat_schedule_nodup _ _ _ hqR

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
