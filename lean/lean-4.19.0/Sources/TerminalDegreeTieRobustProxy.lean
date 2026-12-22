module

public import TerminalDegreeUniformGridAssembly
@[expose] public section

/-!
# The finite grid need not be conditioned on having no ties

For *every* clock array, the proxy is the output of the literal shared
singleton scanner on each existing undirected prefix edge. It is a
simple subgraph regardless of ties. On the injective event, this same
scan agrees with the genuine terminal graph. Consequently conditional
seed truth rates and pointwise censor brackets remain valid on all
finite tapes, and the grid tie debt is paid exactly once at the end.
-/
namespace JSP960.TerminalDegreeAdaptive
open CriticalQuery
noncomputable section

def degreeTieProxy {V : Type*} (G : SimpleGraph V) (answer : Sym2 V→Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ answer s(u,v)=true
  symm := ⟨fun _ _ h =>
    ⟨G.adj_symm h.1, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

theorem degree_tie_proxy_below {V : Type*} (G : SimpleGraph V) (answer : Sym2 V→Bool) :
    degreeTieProxy G answer≤G :=
  fun _ _ h=>h.1

theorem degree_tie_proxy_true_on_prefix_site {V : Type*} (G : SimpleGraph V)
    (answer : Sym2 V→Bool) {u v : V} (h : G.Adj u v) :
    (degreeTieProxy G answer).Adj u v ↔ answer s(u,v)=true := by
  simp [degreeTieProxy,h]

theorem degree_tie_proxy_rank_graph {V : Type*} (G H : SimpleGraph V)
    (answer : Sym2 V→Bool) (hs : H≤G)
    (ha : ∀ u v,G.Adj u v→(answer s(u,v)=true ↔ H.Adj u v)) :
    degreeTieProxy G answer=H := by
  ext u v
  constructor
  · intro h
    exact (ha u v h.1).mp h.2
  · intro h
    exact ⟨hs h,(ha u v (hs h)).mpr h⟩

/-- The literal degree certificate is valid pointwise even if every
mesh value is tied; no genuine priority-rank event is used here. -/
theorem degree_tie_proxy_censor_bracket {V : Type*} (G : SimpleGraph V)
    (answer : Sym2 V→Bool) (checked : V→V→Option Bool)
    (hc : ∀ u v b,checked u v=some b→answer s(u,v)=b)
    (u v : V) (huv : G.Adj u v) :
    (degreeLowerCertificate (checked u v)=true→(degreeTieProxy G answer).Adj u v) ∧
      ((degreeTieProxy G answer).Adj u v→degreeUpperCertificate (checked u v)=true) := by
  rw [degree_tie_proxy_true_on_prefix_site _ _ huv]
  exact degree_certificate_pointwise _ _ (hc u v)

#print axioms degree_tie_proxy_censor_bracket
end
end JSP960.TerminalDegreeAdaptive
