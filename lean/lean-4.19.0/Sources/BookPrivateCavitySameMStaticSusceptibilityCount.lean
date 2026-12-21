module

public import BookPrivateCavitySameMStaticForestMomentBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def connectedMarkedPairs (R : Finset V) (comp : V→J) : Finset (V×V) :=
  (R×ˢR).filter fun xy=>comp xy.1=comp xy.2

omit [Fintype V] in
theorem connectedMarkedPairs_card_eq (R : Finset V) (comp : V→J) :
    ((connectedMarkedPairs R comp).card:ℝ)=restrictedComponentSquareMass R comp := by
  unfold restrictedComponentSquareMass restrictedComponentSize
  let B (j : J) := R.filter (fun x=>comp x=j)
  let F (j : J) := B j×ˢB j
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s:=connectedMarkedPairs R comp) (t:=(Finset.univ : Finset J)) (g:=fun z=> comp z.1)
  have hCard (j : J) :
      ({x ∈ connectedMarkedPairs R comp | comp x.1=j}:Finset (V×V)).card=(B j).card^2 := by
    have he : ({x ∈ connectedMarkedPairs R comp | comp x.1=j}:Finset (V×V))=F j := by
      ext z
      simp only [connectedMarkedPairs,Finset.mem_filter,Finset.mem_product,F,B]
      aesop
    rw [he,Finset.card_product,pow_two]
  simp only [Finset.mem_univ,Finset.filter_true_of_mem (fun _ _=>Finset.mem_univ _),hCard] at h
  exact_mod_cast (show (connectedMarkedPairs R comp).card=∑ i,(B i).card^2 from by simpa using h.symm)

omit [Fintype V] in
theorem susceptibility_power_counts_marked_tuples (R : Finset V) (comp : V→J) (s : ℕ) :
    (restrictedComponentSquareMass R comp)^s=
      (Fintype.card (Fin s→{z // z∈connectedMarkedPairs R comp}):ℝ) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,connectedMarkedPairs_card_eq]

end JSP960.BookPrivateCavity.SameM
