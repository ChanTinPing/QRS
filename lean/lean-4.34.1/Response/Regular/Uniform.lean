module

public import Response.Regular.Sockets
public import Response.Regular.ProjectionLaw
@[expose] public section

open Equiv SimpleGraph
open scoped Classical
noncomputable section
namespace Response.Regular

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem orient_pairs {f : I → I} (inv : Function.Involutive f) (free : ∀ i, f i ≠ i)
    (S : Finset I) (closed : ∀ i ∈ S, f i ∈ S) :
    ∃ L : List (I × I), (endpoints L).Nodup ∧ (endpoints L).toFinset = S ∧
      ∀ e ∈ L, f e.1 = e.2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq | ⟨i,hi⟩
    · exact ⟨[],by simp [endpoints],by simp [endpoints,eq],by simp⟩
    let T := (S.erase i).erase (f i)
    have sub : T ⊂ S :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
    have mem (x : I) : x ∈ T ↔ x ≠ f i ∧ x ≠ i ∧ x ∈ S := by simp [T]
    have ct : ∀ x ∈ T, f x ∈ T := by
      intro x hx
      obtain ⟨hf,hne,hx'⟩ := (mem _).mp hx
      exact (mem _).mpr ⟨inv.injective.ne hne,fun e => hf ((inv x).symm.trans (congrArg f e)),
        closed _ hx'⟩
    obtain ⟨L,nd,cover,good⟩ := ih T sub ct
    have ni : i ∉ endpoints L := by
      rw [← List.mem_toFinset,cover,mem]
      simp
    have nf : f i ∉ endpoints L := by
      rw [← List.mem_toFinset,cover,mem]
      simp
    refine ⟨(i,f i)::L,?_,?_,?_⟩
    · change (i :: f i :: endpoints L).Nodup
      simp [ni,nf,nd,(free i).symm]
    · change (i :: f i :: endpoints L).toFinset = S
      rw [List.toFinset_cons,List.toFinset_cons,cover]
      unfold T
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨free _,closed _ hi⟩),Finset.insert_erase hi]
    · simpa using good

def matchProb (τ f : I → I) : ℝ :=
  (∑ σ : Perm I, if mate τ σ = f then (1:ℝ) else 0) / (Fintype.card (Perm I) : ℝ)

theorem match_uniform {τ f : I → I} (ti : Function.Involutive τ) (tf : ∀ i, τ i ≠ i)
    (inv : Function.Involutive f) (free : ∀ i, f i ≠ i) :
    matchProb τ f =
      ∏ i ∈ Finset.range (Fintype.card I / 2), ((Fintype.card I : ℝ) - (2*i+1))⁻¹ := by
  obtain ⟨L,nd,cover,good⟩ := orient_pairs inv free Finset.univ (by simp)
  have size := congrArg Finset.card cover
  rw [List.toFinset_card_of_nodup nd,ep_size,Finset.card_univ] at size
  have eq (σ : Perm I) : holds τ L σ ↔ mate τ σ = f := by
    constructor
    · intro h
      funext i
      have mem : i ∈ endpoints L := by rw [← List.mem_toFinset,cover]; simp
      obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      have a := good e he
      have b := h e he
      rcases hm with rfl | rfl
      · exact b.trans a.symm
      · have mi : Function.Involutive (mate τ σ) := by intro x; simp [mate,ti _]
        exact ((congrArg (mate τ σ) b.symm).trans (mi _)).trans
          (((congrArg f a.symm).trans (inv _)).symm)
    · intro h e he
      rw [h]; exact good e he
  rw [show Fintype.card I / 2 = L.length by omega,← pin_probability τ ti tf L nd]
  simp only [matchProb,pinCount,eq]


variable {n d : ℕ}
abbrev socket (n d : ℕ) := Fin n × Fin d

def graphMass (τ : socket n d → socket n d) (G : SimpleGraph (Fin n)) : ℝ :=
  (∑ σ : Perm (socket n d), if realizes G (mate τ σ) then (1:ℝ) else 0) /
    (Fintype.card (Perm (socket n d)) : ℝ)

def matchingConst (n d : ℕ) :=
  ∏ i ∈ Finset.range (Fintype.card (socket n d) / 2),
    ((Fintype.card (socket n d) : ℝ) - (2*i+1))⁻¹

theorem graph_mass_count {τ : socket n d → socket n d}
    (ti : Function.Involutive τ) (tf : ∀ i, τ i ≠ i) (G : SimpleGraph (Fin n)) :
    graphMass τ G = (Fintype.card (SocketsOver G d) : ℝ) * matchingConst n d := by
  have sep (σ : Perm (socket n d)) :
      (if realizes G (mate τ σ) then (1:ℝ) else 0) =
      ∑ f : SocketsOver G d, if mate τ σ = f.val then (1:ℝ) else 0 := by
    by_cases ok : realizes G (mate τ σ)
    · let p : SocketsOver G d := ⟨mate τ σ,ok⟩
      have h (f : SocketsOver G d) : mate τ σ = f.val ↔ p = f :=
        ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
      simp [ok,h]
    · have h (f : SocketsOver G d) : mate τ σ ≠ f.val :=
        fun eq => ok (eq.symm ▸ f.property)
      simp [ok,h]
  have each (f : SocketsOver G d) : matchProb τ f.val = matchingConst n d := by
    apply match_uniform ti tf f.property.1
    rintro ⟨v,i⟩ eq
    have edge : G.Adj v v := (f.property.2.2 _ _).mpr ⟨i,congrArg Prod.fst eq⟩
    exact edge.ne rfl
  unfold graphMass
  simp_rw [sep]
  rw [Finset.sum_comm,div_eq_mul_inv,Finset.sum_mul]
  have eq : (∑ f : SocketsOver G d, matchProb τ f.val) =
      (Fintype.card (SocketsOver G d) : ℝ) * matchingConst n d := by simp [each]
  simpa only [matchProb,div_eq_mul_inv] using eq

/-- Conditional on obtaining a simple graph, the socket law gives uniform
mass to the labelled regular graphs, for every graph statistic. -/
theorem graph_conditioned {τ : socket n d → socket n d}
    (ti : Function.Involutive τ) (tf : ∀ i, τ i ≠ i)
    (g : SimpleGraph (Fin n) → ℝ) :
    (∑ G, graphMass τ G * g G) / (∑ G, graphMass τ G) =
      (∑ G ∈ sample d n, g G) / ((sample d n).card : ℝ) := by
  have pos : 0 < matchingConst n d := by
    unfold matchingConst
    apply Finset.prod_pos
    intro i hi
    apply inv_pos.mpr
    apply sub_pos.mpr
    have lt := Finset.mem_range.mp hi
    exact_mod_cast (show 2*i+1 < Fintype.card (socket n d) by omega)
  have agg (h : SimpleGraph (Fin n) → ℝ) :
      (∑ G, graphMass τ G * h G) = matchingConst n d *
        ((d.factorial ^ n : ℕ) * ∑ G ∈ sample d n, h G) := by
    rw [← projection_law,Finset.mul_sum]
    exact Finset.sum_congr rfl fun G _ => by rw [graph_mass_count ti tf]; ring
  have mass := agg (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at mass
  rw [agg,mass,← mul_assoc,← mul_assoc (matchingConst n d)]
  exact mul_div_mul_left _ _ (by positivity)

end Response.Regular
