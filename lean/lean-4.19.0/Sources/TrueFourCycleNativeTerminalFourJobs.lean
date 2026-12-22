module

public import TrueFourCycleNativeTerminalSupport
public import TrueFourCycleFourTerminalOverflowAnnealed
@[expose] public section

/-! The four actual terminal scanner jobs are already the two given
raw replicas at each of two prescribed roots. The Bool and Fin 2
representations are exact reindexings, not another source of clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeFin2Tape {os : List Offer} (r : OfferType os×Bool→ℝ) : OfferType os×Fin 2→ℝ :=
  fun z => r (z.1,decide (z.2.val=1))

theorem nativeFin2Tape_injective {os : List Offer} (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) : Function.Injective (nativeFin2Tape r) := by
  rintro ⟨a,j⟩ ⟨b,k⟩ h
  have h' := hr h
  apply Prod.ext
  · exact congrArg (fun z : OfferType os×Bool => z.1) h'
  · apply Fin.ext
    have hB : decide (j.val=1)=decide (k.val=1) := congrArg Prod.snd h'
    change j.val=k.val
    have hj := j.isLt
    have hk := k.isLt
    by_cases hJ : j.val=1
    · have hK : k.val=1 := of_decide_eq_true (hB.symm.trans (decide_eq_true hJ))
      exact hJ.trans hK.symm
    · have hK : k.val≠1 := fun hh => hJ (of_decide_eq_true (hB.trans (decide_eq_true hh)))
      omega

def nativeTerminalJob {g : Graph} {os : List Offer} {B : ℕ}
    (pivot : Offer) (r : OfferType os×Bool→ℝ)
    (e : HostEdge g) (b : Bool) : MixedJob (Address Unit g os B) (Call Unit g os B) ℝ where
  get := twoRawForwardGetter pivot r b
  root := nativeTerminalRoot B e
  cutoff := 2

theorem native_four_terminal_jobs_exact
    {g : Graph} {os : List Offer} {B : ℕ} (pivot : Offer) (r : OfferType os×Bool→ℝ)
    (e f : HostEdge g) :
    actualFourTerminalJobs pivot (nativeFin2Tape r)
      (nativeTerminalRoot (os:=os) B e) (nativeTerminalRoot B f) 2 =
      [nativeTerminalJob pivot r e false,nativeTerminalJob pivot r e true,
        nativeTerminalJob pivot r f false,nativeTerminalJob pivot r f true] := by
  let J (j : Fin 4) : MixedJob (Address Unit g os B) (Call Unit g os B) ℝ :=
    ⟨fun o => rawReplicaPriority os (nativeFin2Tape r) (fourTerminalReplica pivot j) o.2.val,
      (if j.val < 2 then nativeTerminalRoot (os:=os) B e else nativeTerminalRoot B f),2⟩
  change List.ofFn J=_
  have hLen : (List.ofFn J).length=4 := List.length_ofFn
  apply List.ext_get (by exact hLen)
  intro n h1 h2
  rw [List.get_ofFn]
  have hn : n < 4 := hLen ▸ h1
  change J ⟨n, hn⟩ = _
  have h3 : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h3 with rfl|rfl|rfl|rfl
  all_goals
    simp only [J, List.get_cons_succ]
    simp [nativeTerminalJob, fourTerminalReplica, rawReplicaPriority, nativeFin2Tape, List.get]
    funext a
    by_cases h : a.2.val=pivot <;>
      simp [twoRawForwardGetter, h]

def terminalSeen {g : Graph} (e f : HostEdge g) : Finset ℕ :=
  {e.val.1,e.val.2,f.val.1,f.val.2}

theorem terminal_seen_card {g : Graph} (e f : HostEdge g) : (terminalSeen e f).card≤4 := by
  unfold terminalSeen
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_le_three) _)

theorem terminal_seed_is_inside {g : Graph} (e f : HostEdge g) :
    ({e.val,f.val} : Finset Edge)⊆within (terminalSeen e f) g.toFinset := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|hb
  · exact Finset.mem_filter.mpr ⟨e.property,by simp [terminalSeen]⟩
  · obtain rfl := Finset.mem_singleton.mp hb
    exact Finset.mem_filter.mpr ⟨f.property,by simp [terminalSeen]⟩

theorem terminal_focus_covered {g : Graph} {os : List Offer} {B : ℕ} (e f : HostEdge g) :
    coversFocus (terminalSeen e f) (physicalCall (nativeTerminalRoot (os:=os) B e)).focus ∧
      coversFocus (terminalSeen e f) (physicalCall (nativeTerminalRoot (os:=os) B f)).focus := by
  rw [nativeTerminalRoot_focus,nativeTerminalRoot_focus]
  constructor <;> intro a ha <;> obtain rfl := Finset.mem_singleton.mp ha <;> simp [terminalSeen]

end
end JSP960.TrueFourCycle
