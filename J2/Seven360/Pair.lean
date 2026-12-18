module

public import J2.Seven360.Leading

/-! # The first coefficient of the eight-row minor at two sevens -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

open Minors Hankel
open Octuple (Slot weight basis level degree four)
variable {w : K} {g : K[X]} {L' : ℕ → K[X]}

theorem Grid.same (c : Grid P Q Z {z,w}) (h : Sites b P Q f J {z,w} M)
    (hne : z ≠ w) (hn : 2*b+52 ≤ n) (r u : Fin 4)
    (t : Read P (vertical (weight z w r.val 4)*vertical (weight z w u.val 4)*Q) T (2*b) n g) :
    At (8+r.val+u.val) (expand K 2 g) (four (ray Z z (z-w)) r u) := by
  have hz : z ∈ ({z,w} : Finset K) := by simp
  have he : nodes (({z,w} : Finset K).erase z) = X-C w := by
    rw [Finset.erase_insert (by simp [hne])]
    simp [nodes]
  have ha : (derivative (nodes {z,w})).eval z = z-w := by
    rw [nodes_derivative hz,he,eval_sub,eval_X,eval_C]
  rw [← map_mul] at t
  rw [four,Matrix.of_apply,← ha,add_assoc]
  apply c.edge h (k := 13) (by simp [hne]) hn hz t (by omega)
  rw [nodes_split hz,he,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  unfold weight
  rw [pow_add]
  ring

theorem Grid.cross (c : Grid P Q Z {z,w}) (h : Sites b P Q f J {z,w} M)
    (hne : z ≠ w) (hn : 2*b+52 ≤ n) (r u : Fin 4)
    (t : Read P (vertical (weight z w r.val 4)*vertical (weight w z u.val 4)*Q) T (2*b) n g) :
    At (8+r.val+u.val) (expand K 2 g) 0 := by
  rw [← map_mul] at t
  refine At.zero (X_pow_dvd_iff.mpr ?_ : X^(8+(r.val+u.val+1)) ∣ expand K 2 g) (by omega)
  intro i hi
  apply c.zero h (k := 13) (by simp [hne]) hn t (by omega : r.val+u.val+1 ≤ 7) _ hi
  rw [show nodes {z,w} = (X-C z)*(X-C w) by simp [nodes,hne],mul_pow,weight,weight,
    mul_comm ((X-C w)^u.val),mul_mul_mul_comm,← pow_add,← pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

omit [CharZero K] [IsAlgClosed K] in
theorem transfer {g t : K[X]} {v : K} (ha : At (i*2) (expand K 2 g) v) (hv : v ≠ 0)
    (he : ∀ j, g.coeff j = a*t.coeff j) :
    X^i ∣ t ∧ t.coeff i ≠ 0 := by
  have hn := ha.coeff.trans_ne hv
  rw [coeff_expand_mul (by decide : 0 < 2),he] at hn
  refine ⟨X_pow_dvd_iff.mpr ?_,right_ne_zero_of_mul hn⟩
  intro j hj
  have hh := (ha.smaller (show j*2 < i*2 by omega)).coeff
  rw [coeff_expand_mul (by decide : 0 < 2),he] at hh
  exact (mul_eq_zero.mp hh).resolve_left (left_ne_zero_of_mul hn)

theorem twin (h : Sites b P Q f J {z,w} M) (hne : z ≠ w) (hn : 2*b+52 ≤ n)
    (t : Minors.Table P Q T (2*b) n 7 L') :
    X^44 ∣ (principal L' 8).det ∧ (principal L' 8).det.coeff 44 ≠ 0 := by
  obtain ⟨Z,c⟩ := h.clear
  have hr : Sites b P Q f J {w,z} M := by rw [Finset.pair_comm]; exact h
  have cr : Grid P Q Z {w,z} := by rw [Finset.pair_comm]; exact c
  obtain ⟨A,ha,d,hd⟩ := t.change_scale (finSumFinEquiv : Slot ≃ Fin 8) (basis z w) (degree z w)
  let π := (expand K 2).toRingHom
  let G := Matrix.fromBlocks (four (ray Z z (z-w))) 0 0 (four (ray Z w (w-z)))
  have hg : G.det ≠ 0 := by
    rw [show G = _ from rfl,Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero (c.angular h (by simp) (sub_ne_zero.mpr hne)).2.2
      (cr.angular hr (by simp) (sub_ne_zero.mpr hne.symm)).2.2
  have hw (r u : Slot) :
      At ((8+level r)+level u) (π.mapMatrix A r u) (G r u) := by
    rcases r with r|r <;> rcases u with u|u
    · exact c.same h hne hn r u (ha (.inl r) (.inl u))
    · exact c.cross h hne hn r u (ha (.inl r) (.inr u))
    · exact cr.cross hr hne.symm hn r u (ha (.inr r) (.inl u))
    · exact cr.same hr hne.symm hn r u (ha (.inr r) (.inr u))
  have H := (At.det (r := fun r => 8+level r) (s := level) hw)
  have hs : (∑ r : Slot, (8+level r))+(∑ u : Slot, level u) = 44*2 := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_succ,level]
  rw [hs,← RingHom.map_det] at H
  exact transfer (i := 44) H hg hd

end J2.Seven360
