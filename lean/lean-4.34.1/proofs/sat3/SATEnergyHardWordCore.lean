module

public import SATEnergyOrdinaryJoinSignedWords
@[expose] public section

/-! Whole ordered variable words and sign-preserving views retain hard
hits exactly when the payload read retains the bit used by the test. -/
noncomputable section
open scoped Classical
open Response.SATModel.CensusReturn
namespace Response.SATModel.EnergyBridge

def signedWordSeesHit {X : Type} (hit : X→Bool) (w : CountedReport (Bool×X)) (s : Bool) : Prop :=
  ∃ i : Fin w.1,(w.2 i).1=s ∧ hit (w.2 i).2=true

def hardMarkFromWordHits {X : Type} (hit : X→Bool) (w : CountedReport (Bool×X)) : Option Bool :=
  if signedWordSeesHit hit w true then some true
  else if signedWordSeesHit hit w false then some false
  else none

theorem signedWordSeesHit_rawRead {X Y : Type} (f : X→Y) (hX : X→Bool) (hY : Y→Bool)
    (h : ∀ x,hY (f x)=hX x) (w : CountedReport (Bool×X)) (s : Bool) :
    signedWordSeesHit hY (rawRead (Prod.map id f) w) s ↔ signedWordSeesHit hX w s := by
  cases w with
  | mk n a =>
    change (∃ i : Fin n,(a i).1=s ∧ hY (f (a i).2)=true) ↔ _
    simp only [h,signedWordSeesHit]

theorem hardMarkFromWordHits_rawRead {X Y : Type} (f : X→Y) (hX : X→Bool) (hY : Y→Bool)
    (h : ∀ x,hY (f x)=hX x) (w : CountedReport (Bool×X)) :
    hardMarkFromWordHits hY (rawRead (Prod.map id f) w)=hardMarkFromWordHits hX w := by
  unfold hardMarkFromWordHits
  rw [signedWordSeesHit_rawRead f hX hY h,signedWordSeesHit_rawRead f hX hY h]

theorem signedWordSeesHit_join_false {X : Type} (hit : X→Bool) (l r : CountedReport X) :
    signedWordSeesHit hit (joinSignedWords l r) false ↔ ∃ i : Fin l.1,hit (l.2 i)=true := by
  constructor
  · rintro ⟨i,hi,hHit⟩
    revert hi hHit
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · intro _ hj
      exact ⟨j,by simpa only [joinSignedWords,Fin.addCases_left] using hj⟩
    · intro hj _
      simp [joinSignedWords,Fin.addCases_right] at hj
  · rintro ⟨j,hj⟩
    exact ⟨Fin.castAdd r.1 j,by simp [joinSignedWords,Fin.addCases_left],
      by simpa only [joinSignedWords,Fin.addCases_left] using hj⟩

theorem signedWordSeesHit_join_true {X : Type} (hit : X→Bool) (l r : CountedReport X) :
    signedWordSeesHit hit (joinSignedWords l r) true ↔ ∃ i : Fin r.1,hit (r.2 i)=true := by
  constructor
  · rintro ⟨i,hi,hHit⟩
    revert hi hHit
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · intro hj _
      simp [joinSignedWords,Fin.addCases_left] at hj
    · intro _ hj
      exact ⟨j,by simpa only [joinSignedWords,Fin.addCases_right] using hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨Fin.natAdd l.1 j,by simp [joinSignedWords,Fin.addCases_right],
      by simpa only [joinSignedWords,Fin.addCases_right] using hj⟩

def cavityHardMarkFromWordHits {X : Type} (hit : X→Bool)
    (w : CountedReport (Bool×X)) (incoming : Bool) : Option Bool :=
  if signedWordSeesHit hit w true then some false
  else if incoming=true ∨ signedWordSeesHit hit w false then some true else none

theorem cavityHardMarkFromWordHits_rawRead {X Y : Type} (f : X→Y)
    (hX : X→Bool) (hY : Y→Bool) (h : ∀ x,hY (f x)=hX x)
    (w : CountedReport (Bool×X)) (b : Bool) :
    cavityHardMarkFromWordHits hY (rawRead (Prod.map id f) w) b =
      cavityHardMarkFromWordHits hX w b := by
  unfold cavityHardMarkFromWordHits
  rw [signedWordSeesHit_rawRead f hX hY h,signedWordSeesHit_rawRead f hX hY h]


#print axioms hardMarkFromWordHits_rawRead
#print axioms signedWordSeesHit_join_false
#print axioms signedWordSeesHit_join_true
#print axioms cavityHardMarkFromWordHits_rawRead
end Response.SATModel.EnergyBridge
