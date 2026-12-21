module

public import FVTailWindow
@[expose] public section

/-!
# Deletion of the incident bonds in a band of distances

On either side we enumerate distances r+1 through r+M. The interaction
coefficient contains the inverse temperature. Both signs in the bond
are included so the restoring tilt is exactly a partial field sum up to
the fixed sign at the centre.
-/
namespace FVTail
open Filter FVExterior SpinChain ChainBoundary FVGibbs
open InfiniteExterior (Ω naturalCut)
open scoped Topology
noncomputable section

abbrev Band (M : ℕ) := Fin M × Bool
variable {L M n r : ℕ} {i z : ℤ}

def key (i : ℤ) (r : ℕ) (e : Band M) : Key :=
  if e.2 then (i-(r+e.1.val+1:ℕ),i) else (i,i+(r+e.1.val+1:ℕ))

def decay (β σ : ℝ) (k : ℕ) := β * ((k+1:ℕ):ℝ)^(-σ)

def coefficient (β σ : ℝ) (r : ℕ) (e : Band M) := decay β σ (r + e.1.val)

def signs (z i : ℤ) (r : ℕ) (e : Band M) (x : Spin L) :=
  spin (extend z x) (key i r e).1 * spin (extend z x) (key i r e).2

theorem signs_abs (z i : ℤ) (r : ℕ) (e : Band M) (x : Spin L) :
    |signs z i r e x| = 1 := by
  unfold signs spin
  split_ifs <;> norm_num

theorem key_inj (i : ℤ) (r : ℕ) : Function.Injective (key (M := M) i r) := by
  rintro ⟨a,_|_⟩ ⟨b,_|_⟩ h <;> simp [key,Fin.ext_iff] at h ⊢ <;> omega

theorem key_mem (hi : i ∈ Set.Ico z (z + L)) (hn : r + M ≤ n) (e : Band M) :
    key i r e ∈ Set.range (address (L := L) (n := n) z) := by
  have h := e.1.isLt
  simp only [Set.mem_Ico] at hi
  unfold key
  split
  · exact listed (by omega) (by omega) (by omega) (.inr hi)
  · exact listed (by omega) (by omega) (by omega) (.inl hi)

theorem key_kernel (z i : ℤ) (r : ℕ) (β σ : ℝ) (x : Spin L) (e : Band M) :
    kernel β σ (extend z x) (key i r e) = coefficient β σ r e * signs z i r e x := by
  have h : ((key i r e).2 - (key i r e).1).natAbs = r + e.1.val + 1 := by
    unfold key
    split <;> dsimp <;> omega
  rw [kernel,h]
  rfl

private theorem delete_sum {A I : Type} [Fintype A] [Fintype I] {u : A → Key} {k : I → Key}
    (hu : Function.Injective u) (hk : Function.Injective k)
    (h : ∀ e, k e ∈ Set.range u) (F : Key → ℝ) (ω : Ω) :
    (∑ a, F (u a) * ω (u a)) - (∑ a, F (u a) * erase k ω (u a)) =
      ∑ e, F (k e) * chosen k ω e := by
  classical
  have hs (a : A) : F (u a) * ω (u a) - F (u a) * erase k ω (u a) =
      ∑ e, if k e = u a then F (k e) * chosen k ω e else 0 := by
    by_cases ha : u a ∈ Set.range k
    · obtain ⟨e,he⟩ := ha
      rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e),ite_eq_left he]
      · simp only [chosen, erase, he, ite_eq_left (show u a ∈ Set.range k from ⟨e,he⟩),
          mul_zero, sub_zero]
      · exact fun w _ hw => ite_eq_right (fun hh => hw (hk (hh.trans he.symm)))
    · have he (e : I) : k e ≠ u a := fun hh => ha ⟨e,hh⟩
      simp only [erase,ite_eq_right ha, he, ↓reduceIte, sub_self, Finset.sum_const_zero]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨a,ha⟩ := h e
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha.symm]
  exact fun b _ hb => ite_eq_right (fun hh => hb (hu (hh.symm.trans ha.symm)))

def frozen (z : ℤ) (β σ : ℝ) (ω : Ω) (x : Spin L) :=
  limsup (cut z β σ ω x) atTop

theorem erase_eq (β σ : ℝ) (ω : Ω) (hi : i ∈ Set.Ico z (z + L))
    (h : ∀ j : Fin L, Tendsto (fun n => naturalCut z σ j n ω) atTop
      (𝓝 ((project L z σ ω).2 j))) (r M : ℕ) (x : Spin L) :
    full z β σ ω x = frozen z β σ (erase (key (M := M) i r) ω) x +
      potential (coefficient β σ r) (signs z i r) (chosen (key (M := M) i r) ω) x := by
  let k := key (M := M) i r
  let T := potential (coefficient β σ r) (signs z i r) (chosen k ω) x
  have ht : Tendsto (cut z β σ (erase k ω) x) atTop (𝓝 (full z β σ ω x - T)) := by
    refine ((cut_limit z β σ ω x h).sub_const T).congr' ?_
    filter_upwards [eventually_ge_atTop (r+M)] with n hn
    have hh := delete_sum (address_inj z) (key_inj i r) (key_mem hi hn)
      (kernel β σ (extend z x)) ω
    apply sub_eq_iff_eq_add'.mpr
    apply sub_eq_iff_eq_add.mp
    unfold cut T potential k
    refine hh.trans (Finset.sum_congr rfl fun e _ => ?_)
    rw [key_kernel]
    ring
  exact sub_eq_iff_eq_add.mp ht.limsup_eq.symm

end
end FVTail
