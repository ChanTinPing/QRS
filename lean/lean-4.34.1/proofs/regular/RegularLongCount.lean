module

public import RegularLongPins
public import RegularEmbeddingCount
@[expose] public section

/-! Marking one of the distinct sockets of a cycle gives a bijection
with directed tours. This also counts cycles avoiding an arbitrary vertex set. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit
namespace Long

variable {n d L : ℕ} [NeZero L]

theorem rooted_inj {z y : Tour n d L} (h : pins z = pins y)
    (start : out z 0 = out y 0) : z = y := by
  have next (i : Fin L) (e : out z i = out y i) : inn z (i+1) = inn y (i+1) := by
    have mem : edge z i ∈ pins y := h ▸ edge_mem z i
    obtain ⟨j,_,hj⟩ := mem_image.mp mem
    rcases orient_eq hj with he|he
    · have eq := out_inj y (he.1.trans e)
      subst j
      exact he.2.symm
    · exact (distinct y i (j+1) (e.symm.trans he.2.symm)).elim
  have step (i : Fin L) (e : out z i = out y i) : out z (i+1) = out y (i+1) := by
    have eq := next i e
    have mem : out z (i+1) ∈ endpoints (pins y).toList := by
      rw [← h]
      exact endpoints_iff.mpr ⟨_,Or.inl rfl⟩
    obtain ⟨j,hj⟩ := endpoints_iff.mp mem
    have a : z.1 (i+1) = y.1 (i+1) := congrArg Prod.fst eq
    have b : z.1 (i+1) = y.1 j := hj.elim (congrArg Prod.fst) (congrArg Prod.fst)
    have c := y.1.injective (b.symm.trans a)
    subst j
    exact hj.resolve_right (fun k => distinct z _ _ (k.trans eq.symm))
  have o := propagate (p:=fun i => out z i = out y i) 0 start step
  have a (i : Fin L) : inn z i = inn y i := by
    simpa only [sub_add_cancel] using next (i-1) (o _)
  apply Prod.ext
  · exact Function.Embedding.ext fun i => congrArg Prod.fst (o i)
  · funext i
    apply Function.Embedding.ext
    intro b
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact congrArg Prod.snd (o i)
    · exact congrArg Prod.snd (a i)

private def rotate (z : Tour n d L) (a : Fin L) : Tour n d L :=
  (⟨fun i => z.1 (a+i),fun _ _ h => add_left_cancel (z.1.injective h)⟩,
    fun i => z.2 (a+i))

private def reverse (z : Tour n d L) (a : Fin L) : Tour n d L :=
  (⟨fun i => z.1 (a-i),fun _ _ h => sub_right_injective (z.1.injective h)⟩,
    fun i => (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (z.2 (a-i)))

private theorem rotated_pins (z : Tour n d L) (a : Fin L) : pins (rotate z a) = pins z := by
  refine eq_of_subset_of_card_le ?_ (by rw [pins_card,pins_card])
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  change orient (out z (a+i)) (inn z (a+(i+1))) ∈ pins z
  rw [← add_assoc]
  exact edge_mem z _

private theorem reversed_pins (hL : 1 < L) (z : Tour n d L) (a : Fin L) :
    pins (reverse z a) = pins z := by
  refine eq_of_subset_of_card_le ?_ (by rw [pins_card,pins_card])
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have e : edge (reverse z a) i = orient (inn z (a-i)) (out z (a-(i+1))) := by
    simp [edge,reverse,inn,out]
    rfl
  rw [e,← sub_sub]
  have b := edge_mem z (a-i-1)
  have ne := adjacent hL z (a-i-1)
  unfold edge at b
  rw [sub_add_cancel] at b ne
  unfold orient at b ⊢
  split_ifs at b ⊢ <;> first | exact b | omega

theorem reroot (hL : 1 < L) (z : Tour n d L) (x : socket n d)
    (mem : x ∈ endpoints (pins z).toList) :
    ∃ y : Tour n d L, pins y = pins z ∧ out y 0 = x := by
  obtain ⟨i,rfl|rfl⟩ := endpoints_iff.mp mem
  · exact ⟨rotate z i,rotated_pins z i,by change out z (i+0) = _; rw [add_zero]⟩
  · exact ⟨reverse z i,reversed_pins hL z i,by change inn z (i-0) = _; rw [sub_zero]⟩

abbrev Avoid (d L : ℕ) (s : Finset (Fin n)) :=
  (Fin L ↪ ↑(sᶜ : Finset (Fin n))) × (Fin L → Fin 2 ↪ Fin d)

variable {s : Finset (Fin n)}

def forget (z : Avoid d L s) : Tour n d L :=
  (⟨fun i => (z.1 i).val,fun _ _ h => z.1.injective (Subtype.ext h)⟩,z.2)

omit [NeZero L] in
theorem forget_inj : Function.Injective (forget (d:=d) (L:=L) (s:=s)) := by
  intro z y e
  apply Prod.ext
  · exact Function.Embedding.ext fun i =>
      Subtype.ext (congrArg (fun t : Tour n d L => t.1 i) e)
  · exact congrArg (fun t : Tour n d L => t.2) e

theorem avoids (z : Avoid d L s) : Disjoint (vertices (pins (forget z))) s := by
  rw [vertices_pins,Finset.disjoint_left]
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact mem_compl.mp (z.1 i).property

theorem lift_avoiding (z : Tour n d L) (h : Disjoint (vertices (pins z)) s) :
    ∃ y : Avoid d L s, forget y = z := by
  rw [vertices_pins,Finset.disjoint_left] at h
  have good (i : Fin L) : z.1 i ∈ sᶜ :=
    mem_compl.mpr (h (mem_image_of_mem _ (mem_univ i)))
  exact ⟨(⟨fun i => ⟨z.1 i,good i⟩,fun _ _ e =>
    z.1.injective (congrArg Subtype.val e)⟩,z.2),rfl⟩

theorem pointed_count (d i : ℕ) (s : Finset (Fin n)) :
    Fintype.card (Avoid d (i+3) s) =
      ((longPins n d i).filter (fun P => Disjoint (vertices P) s)).card * (2*(i+3)) := by
  let S := (longPins n d i).filter fun P => Disjoint (vertices P) s
  let T := S.sigma fun P => (endpoints P.toList).toFinset
  have size : T.card = S.card * (2*(i+3)) := by
    unfold T
    rw [Finset.card_sigma]
    calc
      _ = ∑ _P ∈ S, 2*(i+3) := by
        refine sum_congr rfl fun P hP => ?_
        obtain ⟨z,rfl⟩ := mem_longPins.mp (mem_filter.mp hP).1
        exact endpoints_card z
      _ = _ := by rw [sum_const,smul_eq_mul]
  change Fintype.card (Avoid d (i+3) s) = S.card * (2*(i+3))
  rw [← size,← card_univ]
  refine card_bij (fun z _ => ⟨pins (forget z),out (forget z) 0⟩) ?_ ?_ ?_
  · intro z _
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_longPins.mpr ⟨_,rfl⟩,avoids z⟩,
      List.mem_toFinset.mpr (endpoints_iff.mpr ⟨_,Or.inl rfl⟩)⟩
  · intro z _ y _ e
    exact forget_inj (rooted_inj (congrArg Sigma.fst e) (congrArg
      (fun p : Σ _P : Pins (socket n d), socket n d => p.2) e))
  · rintro ⟨P,x⟩ h
    obtain ⟨hP,hx⟩ := mem_sigma.mp h
    obtain ⟨hz,dis⟩ := mem_filter.mp hP
    obtain ⟨z,rfl⟩ := mem_longPins.mp hz
    obtain ⟨y,hy,hyx⟩ := reroot (by omega) z x (List.mem_toFinset.mp hx)
    obtain ⟨a,ha⟩ := lift_avoiding y (s:=s) (by rw [hy]; exact dis)
    exact ⟨a,mem_univ _,by simp only [ha,hy,hyx]⟩

end Long

theorem long_count {n : ℕ} (d i : ℕ) (s : Finset (Fin n)) :
    (((longPins n d i).filter (fun P => Disjoint (vertices P) s)).card : ℝ) =
      fresh (i+3) (n-s.card) * ((d:ℝ)^(i+3) * cycleRate ((d:ℝ)-1) (i+2)) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Long.pointed_count d i s)
  unfold Long.Avoid at h
  rw [Fintype.card_prod,Nat.cast_mul,avoiding_embeddings,socket_choices,
    Nat.cast_mul] at h
  push_cast at h
  rw [← cycle_coefficient,← mul_div_assoc]
  exact (eq_div_iff (by positivity)).mpr h.symm

#print axioms long_count
#print axioms long_circuit
#print axioms long_forward
end Response.Regular.PairingLimit
