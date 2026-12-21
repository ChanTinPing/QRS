module

public import ERRequestLaw
public import ERRequestFibre
public import Response.ERLower.PairCompletion
@[expose] public section

/-! Forgetting orientations and the completion gives the uniform
ordered-injection experiment on every feasible inventory. -/
noncomputable section
namespace Response.ERLower.PortPool
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

variable {m : ℕ} {A : Type}
variable (h : ℕ) (rev : A → A) (tag : Slots m → A) (a : Fin (m-h) → A)

def edges (d : BlankOrder rev tag a) :=
  univ.image (fun i => ({d.old (i,false),d.old (i,true)} : Finset (Slots m)))

theorem prefix_edges (e : Extensions h rev tag a) :
    prefixPairs h e.val = edges h rev tag a (readOrder h rev tag a e) := by
  ext u
  simp only [prefixPairs,edges,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i.val,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.castLE (Nat.sub_le m h),i.isLt,rfl⟩

def forgetOrder (d : BlankOrder rev tag a) : ObservedPairs m h := by
  refine ⟨edges h rev tag a d,?_⟩
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (front m h) d.old
    (front_injective m h) d.inj
  let y : Extensions h rev tag a := ⟨e,fun s => by rw [he]; exact d.label s⟩
  have eq : readOrder h rev tag a y = d := Pairing.Attachment.ext he
  exact ⟨e,(prefix_edges h rev tag a y).trans (congrArg (edges h rev tag a) eq)⟩

def graphLaw : Probe.Law (ObservedPairs m h) :=
  if _ : Nonempty (BlankOrder rev tag a) then
    push (uniform (BlankOrder rev tag a)) (forgetOrder h rev tag a)
  else uniform (ObservedPairs m h)

theorem project_request :
    push (requestLaw h rev tag a) (observedPairs h) = graphLaw h rev tag a := by
  apply law_ext
  intro f
  rw [avg_push]
  by_cases hn : Nonempty (BlankOrder rev tag a)
  · have he := (extensions_iff h rev tag a).mpr hn
    rw [requestLaw,dite_eq_left he,avg_push,graphLaw,dite_eq_left hn,avg_push]
    refine Eq.trans ?_ (uniform_read h rev tag a (fun d => f (forgetOrder h rev tag a d)))
    congr 1
    funext e
    exact congrArg f (Subtype.ext (prefix_edges h rev tag a e))
  · have he := mt (extensions_iff h rev tag a).mp hn
    rw [requestLaw,dite_eq_right he,graphLaw,dite_eq_right hn]
    rw [← pair_completion_uniform,avg_mix]
    congr 1
    funext P
    rw [pairCompletion,avg_push]
    change avg _ (fun e : PairCompletions P => f (observedPairs h e.val)) = _
    simp only [show ∀ e : PairCompletions P, observedPairs h e.val = P from fun e => e.property,
      avg_const]

#print axioms project_request
end Response.ERLower.PortPool
