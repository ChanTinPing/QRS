module

public import TrueFourCycleNativeIncomingRepick
@[expose] public section

/-! Choose one real job per ordinal cell, giving priority to the
earliest job that contains it. Each route contributes at most two
changes of eligibility (its interval endpoints). Therefore at
most twice the number of jobs can be discarded to avoid shared
incoming spokes. The argument does not charge for the path length. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

variable {J : Type*} [Fintype J] [LinearOrder J] {L : ℕ}

def activeRepickJobs (lo hi : J→ℕ) (i : Fin L) : Finset J :=
  Finset.univ.filter (fun j=>lo j ≤ i.val ∧ i.val ≤ hi j)

def canonicalRepickJob (lo hi : J→ℕ) (i : Fin L)
    (h : (activeRepickJobs lo hi i).Nonempty) : J :=
  (activeRepickJobs lo hi i).min' h

omit [LinearOrder J] in
private theorem mem_activeRepickJobs (lo hi : J→ℕ) (i : Fin L) (j : J) :
    j∈activeRepickJobs lo hi i ↔ lo j ≤ i.val ∧ i.val ≤ hi j := by
  simp [activeRepickJobs]

theorem canonicalRepickJob_mem (lo hi : J→ℕ) (i : Fin L)
    (h : (activeRepickJobs lo hi i).Nonempty) :
    canonicalRepickJob lo hi i h ∈ activeRepickJobs lo hi i :=
  Finset.min'_mem _ _

theorem adjacent_repicked_jobs_differ_at_job_endpoint
    (lo hi : J→ℕ) {a b : Fin L}
    (ha : (activeRepickJobs lo hi a).Nonempty) (hb : (activeRepickJobs lo hi b).Nonempty)
    (hAB : b.val=a.val+1)
    (hDiff : canonicalRepickJob lo hi a ha ≠ canonicalRepickJob lo hi b hb) :
    b.val=hi (canonicalRepickJob lo hi a ha)+1 ∨ b.val=lo (canonicalRepickJob lo hi b hb) := by
  let A := canonicalRepickJob lo hi a ha
  let B := canonicalRepickJob lo hi b hb
  change b.val=hi A+1 ∨ b.val=lo B
  have hA : lo A ≤ a.val ∧ a.val ≤ hi A := (mem_activeRepickJobs lo hi a A).mp (canonicalRepickJob_mem lo hi a ha)
  have hB : lo B ≤ b.val ∧ b.val ≤ hi B := (mem_activeRepickJobs lo hi b B).mp (canonicalRepickJob_mem lo hi b hb)
  by_cases h₁ : A∈activeRepickJobs lo hi b
  · by_cases h₂ : B∈activeRepickJobs lo hi a
    · have he : A=B := le_antisymm (Finset.min'_le _ _ h₂) (Finset.min'_le _ _ h₁)
      exact (hDiff he).elim
    · right
      have hn : ¬(lo B ≤ a.val ∧ a.val≤hi B) := fun h=>h₂ ((mem_activeRepickJobs lo hi a B).mpr h)
      omega
  · left
    have hn : ¬(lo A≤b.val ∧ b.val≤hi A) := fun h=>h₁ ((mem_activeRepickJobs lo hi b A).mpr h)
    omega

def canonicalRepickDir (lo hi : J→ℕ) (dir : J→Bool) (i : Fin L) : Bool :=
  if h : (activeRepickJobs lo hi i).Nonempty then dir (canonicalRepickJob lo hi i h)
  else false

theorem canonical_repicked_seams_card_le
    (lo hi : J→ℕ) (dir : J→Bool) (S : Finset (Fin L))
    (hCovered : ∀ i∈S,(activeRepickJobs lo hi i).Nonempty) :
    (coneSeamDrop S (canonicalRepickDir lo hi dir)).card≤2*Fintype.card J := by
  classical
  let endpoints := Finset.univ.biUnion (fun j=>({lo j,hi j+1} : Finset ℕ))
  have hSub : (coneSeamDrop S (canonicalRepickDir lo hi dir)).map ⟨Fin.val,Fin.val_injective⟩ ⊆ endpoints := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨hbS,a,haS,hdA,hdB,hAB⟩ := Finset.mem_filter.mp hb
    have ha := hCovered a haS
    have hb := hCovered b hbS
    have hNe : canonicalRepickJob lo hi a ha≠canonicalRepickJob lo hi b hb := by
      intro he
      simp only [canonicalRepickDir,dite_eq_left ha,dite_eq_left hb] at hdA hdB
      rw [he,hdB] at hdA
      cases hdA
    rcases adjacent_repicked_jobs_differ_at_job_endpoint lo hi ha hb hAB hNe with h|h
    · exact Finset.mem_biUnion.mpr ⟨canonicalRepickJob lo hi a ha,Finset.mem_univ _,by simp [h]⟩
    · exact Finset.mem_biUnion.mpr ⟨canonicalRepickJob lo hi b hb,Finset.mem_univ _,by simp [h]⟩
  have hCard : endpoints.card≤2*Fintype.card J := by
    exact Finset.card_biUnion_le.trans
      (by simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>
        (Finset.card_le_two : ({lo j,hi j+1} : Finset ℕ).card≤2)))
  have h := (Finset.card_le_card hSub).trans hCard
  rwa [Finset.card_map] at h

end
end JSP960.TrueFourCycle

