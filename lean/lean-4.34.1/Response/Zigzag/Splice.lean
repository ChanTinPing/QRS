module

public import Response.Zigzag.Model
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n : ℕ}

theorem one_row {G H : Graph n} (v : Fin n)
    (h : ∀ e : Fin n × Fin n, e.1 ≠ v → e ∈ H.val → e ∈ G.val) : chi H ≤ chi G + 1 := by
  obtain ⟨c,hc⟩ := (chi_le G (chi G)).mp le_rfl
  apply (chi_le _ _).mpr
  refine ⟨fun i => if i = v then Fin.last _ else (c i).castSucc, ?_⟩
  intro e he
  have ne : e.1 ≠ e.2 := (mem_filter.mp (mem_powerset.mp H.property he)).2.ne
  dsimp only
  split_ifs with h1 h2 h3
  · exact (ne (h1.trans h2.symm)).elim
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  exact fun he' => hc _ (h e h1 he) (Fin.castSucc_injective _ he')

def splice (p : ℕ → Prop) (x : Graph n × Graph n) : Graph n :=
  ⟨(ER.pairs n).filter (fun e => if p e.1.val then e ∈ x.2.val else e ∈ x.1.val),
    mem_powerset.mpr (filter_subset _ _)⟩

theorem mem_splice (p : ℕ → Prop) (x : Graph n × Graph n) (e : Fin n × Fin n) :
    e ∈ (splice p x).val ↔ (if p e.1.val then e ∈ x.2.val else e ∈ x.1.val) := by
  simp only [splice,mem_filter]
  apply and_iff_right_of_imp
  split
  · exact fun he => mem_powerset.mp x.2.property he
  exact fun he => mem_powerset.mp x.1.property he

def hybrid (j : ℕ) (x : Graph n × Graph n) := splice (· < j) x

def turn (j : ℕ) (x : Graph n × Graph n) :=
  (splice (· = j) x,splice (· = j) x.swap)

theorem turn_turn (j : ℕ) : Function.Involutive (turn (n := n) j) := by
  intro x
  apply Prod.ext <;> apply Subtype.ext <;> ext e <;>
    simp only [turn,mem_splice,Prod.fst_swap,Prod.snd_swap] <;> split <;> simp

def exchange (j : ℕ) := (turn_turn (n := n) j).toPerm

theorem prefix_zero (x : Graph n × Graph n) : hybrid 0 x = x.1 := by
  apply Subtype.ext
  ext e
  simp [hybrid,mem_splice]

theorem prefix_all (x : Graph n × Graph n) : hybrid n x = x.2 := by
  apply Subtype.ext
  ext e
  simp [hybrid,mem_splice,e.1.isLt]

theorem prefixes (j : ℕ) (x : Graph n × Graph n) :
    hybrid j (turn j x) = hybrid (j+1) x ∧ hybrid (j+1) (turn j x) = hybrid j x := by
  constructor <;> apply Subtype.ext <;> ext e <;>
    simp only [hybrid,turn,mem_splice,Prod.fst_swap,Prod.snd_swap] <;> split_ifs <;>
    first | rfl | omega
end Response.Zigzag
