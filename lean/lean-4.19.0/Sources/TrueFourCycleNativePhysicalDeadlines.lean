module

public import TrueFourCycleNativeTrimmedPairSplit
public import TrueFourCycleNativeUniqueCoreGateStep
@[expose] public section

/-! Actual first outside kill at a fixed fuel, before any effective
model comparison. Candidate success is queried at the candidate's own
mark, not at the input cutoff. Hence the same death threshold works
for every cutoff. The strict effective convention is valid at a core
mark because the core type has been removed from the outside roster. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def actualKillerTimes (p : OfferType os → ℝ) (k : ℕ) (c : Call Root g os B) : Finset ℝ := by
  classical
  exact ((catalog c).toFinset.filter (fun o =>
    (timed (fun a=>p a.2) catalog nextCall k (nextCall o) (p o.2)).2=true)).image (fun o=>p o.2)

def actualDeathBound (p : OfferType os → ℝ) (k : ℕ) (c : Call Root g os B) (upper : ℝ) : ℝ :=
  (insert upper (actualKillerTimes p k c)).min' (Finset.insert_nonempty _ _)

theorem mem_actual_killer_times (p : OfferType os → ℝ) (k : ℕ) (c : Call Root g os B) (v : ℝ) :
    v∈actualKillerTimes p k c ↔ ∃ o∈catalog c,p o.2=v ∧
      (timed (fun a=>p a.2) catalog nextCall k (nextCall o) (p o.2)).2=true := by
  classical
  simp only [actualKillerTimes,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  exact ⟨fun ⟨o,⟨hc,hb⟩,hp⟩=>⟨o,hc,hp,hb⟩,fun ⟨o,hc,hp,hb⟩=>⟨o,⟨hc,hb⟩,hp⟩⟩

theorem actual_timed_survivors_le_death_bound
    (p : OfferType os → ℝ) (k : ℕ) (c : Call Root g os B) (u t : ℝ) (ht : t≤u) :
    (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true ↔ t≤actualDeathBound p k c u := by
  classical
  let get (a : Address Root g os B) := p a.2
  let R (a : Address Root g os B) (v : ℝ) := timed get catalog nextCall k (nextCall a) v
  let ord := ordered get (catalog c)
  change (timedBatch R c t ord).2=true ↔ _
  rw [timedBatch_bit_iff_all_eligible_rejected]
  constructor
  · intro h
    apply Finset.le_min'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ht
    obtain ⟨a,ha,hx,hb⟩ := (mem_actual_killer_times p k c x).mp hx
    apply le_of_not_gt
    intro hlt
    have hm : (a,get a)∈ord := (List.mergeSort_perm _ _).mem_iff.mpr
      (List.mem_map_of_mem ha)
    have hlt' : get a<t := by change p a.2<t; rw [hx]; exact hlt
    have hFalse := h (a,get a) hm hlt'
    have hf : true=false := hb.symm.trans hFalse
    cases hf
  · intro h z hz hzT
    have hEq := ordered_mem_value get (catalog c) z hz
    apply Bool.eq_false_iff.mpr
    intro hzTrue
    have hv : (R z.1 (get z.1)).2=true := by rw [←hEq]; exact hzTrue
    have hK : z.2∈actualKillerTimes p k c :=
      (mem_actual_killer_times p k c _).mpr ⟨z.1,fst_mem_of_ordered hz,hEq.symm,hv⟩
    exact (not_le_of_gt hzT) (h.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem hK)))

theorem actual_timed_survivors_lt_death_bound
    (p : OfferType os → ℝ) (k : ℕ) (c : Call Root g os B) (u t : ℝ) (ht : t<u)
    (htie : t∉actualKillerTimes p k c) :
    (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true ↔ t<actualDeathBound p k c u := by
  have hne : t≠actualDeathBound p k c u := by
    intro hs
    have hm := Finset.min'_mem (insert u (actualKillerTimes p k c)) (Finset.insert_nonempty _ _)
    change actualDeathBound p k c u∈insert u (actualKillerTimes p k c) at hm
    rw [←hs] at hm
    rcases Finset.mem_insert.mp hm with h|h
    · exact ht.ne h
    · exact htie h
  rw [actual_timed_survivors_le_death_bound p k c u t ht.le]
  exact ⟨fun h=>lt_of_le_of_ne h hne,le_of_lt⟩

theorem trimmed_actual_core_mark_ne_killer
    (p : OfferType os → ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (o : OfferType os) (ho : o.val∈ban)
    (k : ℕ) (c : Call Root g (trimOffers os ban) B) :
    p o ∉ actualKillerTimes (fun a=>p (thinType ban a)) k c := by
  intro h
  obtain ⟨a,_,hTime,_⟩ := (mem_actual_killer_times (fun a=>p (thinType ban a)) k c (p o)).mp h
  have he := hp hTime
  have ha := List.mem_toFinset.mp a.2.property
  have hNot : a.2.val∉ban := by simpa only [trimOffers,List.mem_filter,decide_eq_true_eq] using (List.mem_filter.mp ha).2
  exact hNot (show (thinType ban a.2).val∈ban from he.symm ▸ ho)

end
end JSP960.TrueFourCycle

