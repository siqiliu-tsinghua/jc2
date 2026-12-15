module

public import J2.DoubleSeven.Axis

/-! # Spacing and pole divisibility for faces of negative slope -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem front_spacing (hi : 0 < i) (hc : i.Coprime j) :
    Gaps j (col (front P n i j)) := by
  have cl {a : ℕ} (ha : (col (front P n i j)).coeff a ≠ 0) : a ≡ n [MOD j] := by
    obtain ⟨d,hd,rfl⟩ := profile_hit (i := 1) ha
    exact (Nat.modEq_iff_dvd' (inward_term_le hi hd)).mpr (inward_congruence hc hd)
  intro a b ha hb hab
  have := (Nat.modEq_iff_dvd' hab.le).mp ((cl ha).trans (cl hb).symm)
  have := Nat.le_of_dvd (by omega : 0 < b-a) this
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Axial.centered (t : Axial P k l) (hz : (border (along P l)).rootMultiplicity z = n) :
    Bound (dir 1 0) (center z P) l ∧ center z (along P l) = along (center z P) l ∧
      Starts (center z (along P l)) n := by
  have hn : border (along P l) ≠ 0 := by rw [t.column]; exact t.top.faceCol_ne (by decide)
  refine ⟨t.top.bound.subst (bound_x _ _) (bound_center (by decide) z),?_,?_,?_⟩
  · simpa only [along,center,shiftY,pow_zero,mul_one] using
      (t.top.bound.reverse_shift (m := 0) (n := 0) (by decide) z).symm
  · rw [border_center]
    exact comp_X_add_C_ne_zero_iff.mpr hn
  · rw [← row_order_zero,border_center,order_comp hn (by rw [derivative_add,derivative_C]; simp)]
    simpa

namespace Outer

theorem right_shifted (h : Outer P Q R f J) (z : K) :
    RightOrders (center z P) 40 8 := by
  have ho : (f.comp (X+C z)).rootMultiplicity (-z) = 7 := by
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp)]
    simp [h.leftRoot]
  exact ((h.toData.toFace.translate z).outward (z := -z) (by decide) (by decide)
    (by decide) (by omega) (by omega)).2

theorem spacing (h : Outer P Q R f J) (t : Axial P k l)
    (hz : (border (along P l)).rootMultiplicity z = n)
    (hi : 0 < i) (hj : 0 < j) (hc : i.Coprime j)
    (he : (j:ℤ)*8 < j*l-i*(n:ℤ))
    (hp : Bound (inward i j) (center z (along P l)) (-((i:ℤ)*n)))
    (hw : Wide (front (center z (along P l)) n i j)) :
    8*j ≤ n ∧ (l = 24 → n = 16 → i = 1 → j = 2 → False) := by
  obtain ⟨hb,eq,hs⟩ := t.centered hz
  have ht := hs.top hp
  have hd := hs.front_degree hi hj
  have hg := front_spacing (P := center z (along P l)) (n := n) hi hc
  have hv : col (front (center z (along P l)) n i j) ≠ 0 := ht.faceCol_ne (by simp; omega)
  have hm : (col (front (center z (along P l)) n i j)).rootMultiplicity 0 < n := by
    refine lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) ?_
    intro ee
    obtain ⟨a,ha,hf⟩ := full_multiplicity hv hd ee
    rw [map_zero,sub_zero] at hf
    exact hw.not_mono (col_pure_mono (homogeneous_face _ _ _) hj ha hf)
  rw [eq] at ht hd hg hv hm
  obtain ⟨hc',hf⟩ := hb.reverse_face ht (by omega)
  rw [mul_zero,zero_sub,← sub_eq_add_neg] at hc' hf
  change faceCol _ _ _ = col (front (along (center z P) l) n i j) at hf
  rw [← hf] at hd hg hv hm
  obtain ⟨w,_,hh,hv'⟩ := hg.order_at_zero hv (by omega)
  have hdv := (h.right_shifted z).orders (by simp; omega) (by simpa) hc' w
  have hu : 8*j ≤ n := by
    have : j*8 ≤ j*(faceCol _ _ _).rootMultiplicity w :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hh hdv)
    rw [mul_comm 8 j]
    omega
  refine ⟨hu,?_⟩
  rintro rfl rfl rfl rfl
  norm_num at hd hg hv hm hc' hv'
  have hh' (b : K) : (faceCol (dir 2 (-1)) 32 (center z P)).rootMultiplicity b ≤ 8 := by
    by_cases hb : b = 0
    · subst b
      have := (h.right_shifted z).orders (by decide) (by decide) hc' 0
      omega
    have := hg.order_bound hb
    omega
  obtain ⟨b,hb',hd'⟩ := outer_face_pole (c := 3) (h.toData.toFace.centered z) h.jn rfl
    (by decide) (by decide) (by decide) hc' (by omega) (fun b => by have := hh' b; omega)
  have := (h.right_shifted z).orders (by decide) (by decide) hc' b
  have := hh' b
  norm_num at hd'
  omega

end Outer

/-- Once a diagonal group has reached the axis, its eightfold subgroups
have width at least one divided by their number. A group of size
sixteen that stays together has the sharper integral bound. -/
theorem Outer.width (h : Outer P Q R f J) (t : Axial P k l)
    (hz : (border (along P l)).rootMultiplicity z = n)
    (hm : 0 < m) (hc : (n = 8*m ∧ 16 ≤ l) ∨ (n = 16 ∧ l = 24 ∧ m = 1)) :
    Bound (inward 1 m) (center z (along P l)) (-(n:ℤ)) := by
  have hs := (t.centered hz).2.2
  obtain ⟨a,b,ha,hb,_,hp,hw⟩ := Residue.slope hs (by omega) (by omega : 0 < n)
  by_cases ht : b ≤ m*a
  · simpa using Residue.weaken hp hb (u := 1) (v := m) (by simpa)
  have hab : a < b := by have := Nat.le_mul_of_pos_left a hm; omega
  obtain ⟨hg,hf⟩ := hw (Nat.mul_lt_mul_of_pos_right hab (by omega))
  have he : (b:ℤ)*8 < b*l-a*(n:ℤ) := by
    rcases hc with ⟨rfl,hl⟩ | ⟨rfl,rfl,rfl⟩
    · have ht' : (m:ℤ)*a < b := by exact_mod_cast lt_of_not_ge ht
      have hl' : (b:ℤ)*16 ≤ b*l := by gcongr; omega
      push_cast
      linarith
    · push_cast; omega
  obtain ⟨hj,hs'⟩ := h.spacing t hz ha hb hg he hp hf
  exfalso
  have := Nat.le_mul_of_pos_right m ha
  rcases hc with ⟨hn,_⟩|⟨hn,hl,_⟩
  · omega
  · exact hs' hl hn (by omega) (by omega)

theorem Outer.cubic (h : Outer P Q R f J) (t : Axial P 24 16) :
    ∃ p : K[X], p.Monic ∧ p.natDegree = 3 ∧ ∀ z : K,
      (border (along P 16)).rootMultiplicity z = 8*p.rootMultiplicity z := by
  have hn : border (along P 16) ≠ 0 := by rw [t.column]; exact t.top.faceCol_ne (by decide)
  obtain ⟨a,g,ha,hg⟩ := pow_of_orders hn (h.axis_orders t (by decide))
  have hd := t.degree
  rw [hg,natDegree_C_mul ha,natDegree_pow] at hd
  have gn : g ≠ 0 := by rintro rfl; simp at hd
  refine ⟨GD.unitLeading g,GD.unit_monic gn,by rw [GD.unit_degree gn]; omega,fun z => ?_⟩
  rw [hg,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ gn)),
    rootMultiplicity_C,zero_add,order_pow gn,GD.unit_order gn]

end J2.DoubleSeven
