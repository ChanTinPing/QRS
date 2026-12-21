module

public import TrueFourCycleIndependentOffShortSoleAliasFixedSeedRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The actual different-exit label line gives specifically the seed
tested by the stopped fixed-array law. -/
theorem off_short_alias_encode_distinct_host_seed
    (N u : ℕ) (G : Graph) (x a b : ℕ) (R : List ℕ)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hLen : (a::R++[b]).length=u) (hInside : ∀ j∈x::a::R++[b],j<N)
    (hR : 0<R.length) (hRim : (a::R++[b]).Nodup) (hX : x∉a::R++[b])
    (hHost : offShortAliasWheelSeed x a b R⊆G.toFinset) :
    ∃ q : Fin (u+1)→Fin N,
      List.ofFn (fun i=>(q i).val)=x::a::R++[b] ∧
      offShortAliasFixedSeed N u false q⊆G.toFinset ∧
      (offShortAliasFixedSeed N u false q).card=2*u ∧
      bflMomentSeedValid (range N) (offShortAliasFixedSeed N u false q) := by
  let V := x::a::R++[b]
  have hV : V.length=u+1 := by simp only [V,List.cons_append,List.length_cons] at hLen ⊢; omega
  let q := offShortAliasListLabelCode N u V hV hInside
  have hDecode : offShortAliasFixedSeed N u false q=offShortAliasWheelSeed x a b R :=
    (off_short_alias_fixed_seed_read N u false V hV hInside).trans
      (off_short_alias_seed_on_line_distinct x a b R)
  refine ⟨q,?_,?_,?_,?_⟩
  · change List.ofFn (fun i=>(q i).val) = V
    apply List.ext_get
    · rw [List.length_ofFn,hV]
    · intro i hi hj
      rw [List.get_ofFn]
      rfl
  · simpa only [hDecode] using hHost
  · rw [hDecode,off_short_alias_wheel_seed_size x a b R hR hRim hX,hLen]
  · rw [hDecode]
    exact off_short_alias_live_seed_valid N G _ hG hHost

/-- Same exit uses one marked σ extension vertex instead of the
redundant closure slot. It has the identical total label/edge arity. -/
theorem off_short_alias_encode_shared_host_seed
    (N u : ℕ) (G : Graph) (x z a b : ℕ) (R : List ℕ)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hLen : (a::R++[b]).length+1=u) (hInside : ∀ j∈x::z::a::R++[b],j<N)
    (hR : 0<R.length) (hRim : (a::R++[b]).Nodup) (hX : x∉a::R++[b])
    (hZ : z∉a::R++[b]) (hzx : z≠x)
    (hHost : offShortAliasExtendedWheelSeed x a b z R⊆G.toFinset) :
    ∃ q : Fin (u+1)→Fin N,
      List.ofFn (fun i=>(q i).val)=x::z::a::R++[b] ∧
      offShortAliasFixedSeed N u true q⊆G.toFinset ∧
      (offShortAliasFixedSeed N u true q).card=2*u ∧
      bflMomentSeedValid (range N) (offShortAliasFixedSeed N u true q) := by
  let V := x::z::a::R++[b]
  have hV : V.length=u+1 := by simp only [V,List.cons_append,List.length_cons] at hLen ⊢; omega
  let q := offShortAliasListLabelCode N u V hV hInside
  have hDecode : offShortAliasFixedSeed N u true q=offShortAliasExtendedWheelSeed x a b z R :=
    (off_short_alias_fixed_seed_read N u true V hV hInside).trans
      (off_short_alias_seed_on_line_shared x z a b R)
  refine ⟨q,?_,?_,?_,?_⟩
  · change List.ofFn (fun i=>(q i).val) = V
    apply List.ext_get
    · rw [List.length_ofFn,hV]
    · intro i hi hj
      rw [List.get_ofFn]
      rfl
  · simpa only [hDecode] using hHost
  · rw [hDecode,off_short_alias_extended_wheel_seed_size x a b z R hR hRim hX hZ hzx,hLen]
  · rw [hDecode]
    exact off_short_alias_live_seed_valid N G _ hG hHost

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
