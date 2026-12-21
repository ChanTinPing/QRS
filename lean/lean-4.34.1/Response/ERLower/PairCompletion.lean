module

public import Response.ERLower.PairDecode
public import Response.SATGraph.Uniform
@[expose] public section

/-! Complete an observed unordered single-pool partial pairing. No
arbitrary orientation of its old pairs is assigned positive mass. -/
open Finset Real Equiv Response.ER Response.ER.Probe Response.ER.Profile
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph
variable {m h : ℕ}

def prefixPairs (h : ℕ) (e : Perm (Slots m)) : Finset (Finset (Slots m)) :=
  (univ.filter (fun i : Fin m => i.val<m-h)).image (fun i => {e (i,false),e (i,true)})

abbrev ObservedPairs (m h : ℕ) := Set.range (prefixPairs (m:=m) h)

instance observedPairsFintype (m h : ℕ) : Fintype (ObservedPairs m h) := Fintype.ofFinite _

def observedPairs (h : ℕ) (e : Perm (Slots m)) : ObservedPairs m h :=
  ⟨prefixPairs h e,⟨e,rfl⟩⟩

instance observedPairsNonempty (m h : ℕ) : Nonempty (ObservedPairs m h) :=
  ⟨observedPairs h (Equiv.refl _)⟩

abbrev PairCompletions (P : ObservedPairs m h) := {e : Perm (Slots m) // observedPairs h e=P}

instance pairCompletionsNonempty (P : ObservedPairs m h) : Nonempty (PairCompletions P) := by
  obtain ⟨e,he⟩ := P.property
  exact ⟨⟨e,Subtype.ext he⟩⟩

theorem relabel_prefix_pairs (h : ℕ) (e d : Perm (Slots m)) :
    prefixPairs h (e.trans d) = (prefixPairs h e).image (fun s => s.image d) := by
  unfold prefixPairs
  rw [Finset.image_image]
  congr 1
  funext i
  simp

theorem pair_completion_fibre_size (P Q : ObservedPairs m h) :
    Fintype.card (PairCompletions P)=Fintype.card (PairCompletions Q) := by
  obtain ⟨p,hp⟩ := P.property
  obtain ⟨q,hq⟩ := Q.property
  let d := p.symm.trans q
  have he : p.trans d=q := by apply Equiv.ext; intro x; simp [d]
  have hD := relabel_prefix_pairs h p d
  rw [he,hp,hq] at hD
  let E : Perm (Perm (Slots m)) :=
    { toFun e := e.trans d
      invFun e := e.trans d.symm
      left_inv := by intro e; apply Equiv.ext; intro x; simp
      right_inv := by intro e; apply Equiv.ext; intro x; simp }
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv E
  intro e
  change observedPairs h e=P ↔ observedPairs h (e.trans d)=Q
  simp only [Subtype.ext_iff,observedPairs]
  rw [relabel_prefix_pairs, hD]
  exact (Finset.image_inj (Finset.image_injective d.injective)).symm

/-- The attached order is part of the hidden completion, not an
additional conditioning observable on the input partial graph. -/
def pairCompletion (P : ObservedPairs m h) : Probe.Law (Perm (Slots m)) :=
  push (uniform (PairCompletions P)) Subtype.val

theorem pair_completion_uniform :
    mix (uniform (ObservedPairs m h)) pairCompletion = uniform (Perm (Slots m)) := by
  apply law_ext
  intro f
  rw [avg_mix,uniform_sigma (Equiv.sigmaFiberEquiv (observedPairs h))
    (fun P => pair_completion_fibre_size P (observedPairs h (Equiv.refl _)))]
  simp only [pairCompletion,avg_push]
  rfl

theorem pair_completion_cost (q : Probe.Law (ObservedPairs m h)) :
    flatCost (mix q pairCompletion)≤flatCost q :=
  flat_processing q _ pair_completion_uniform

theorem completed_endpoint_reference (order : PairWord V m → Perm (Slots m))
    [Fintype V] [Nonempty V] :
    mix (uniform (ObservedPairs m h)) (fun G => mix (pairCompletion G) (endpointDecoder order)) =
      uniform (PairWord V m) := by
  apply law_ext
  intro f
  rw [avg_mix]
  simp only [avg_mix]
  have H := congrArg (fun L => avg L (fun e => avg (endpointDecoder order e) f)) (pair_completion_uniform (m:=m) (h:=h))
  rw [avg_mix] at H
  rw [H,← avg_mix,endpointDecoder_uniform]

end Response.ERLower

#print axioms Response.ERLower.pair_completion_uniform
#print axioms Response.ERLower.completed_endpoint_reference
