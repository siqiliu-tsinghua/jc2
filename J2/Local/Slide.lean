module

public import J2.Local.Outer

/-! # Passing between two consecutive integer slopes

The same argument works in both directions of the local table. A
nontrivial pure power at an interior slope would force the first
coordinate of the weight to divide its second coordinate.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P : Plane K} {w v : Weight}
    {i m n : ℕ} {z : K} {u t : ℤ}

abbrev CornerBound (w : Weight) (P : Plane K) (i m : ℕ) := Bound w P (wt w (idx i m))

abbrev MonoCorner (w : Weight) (P : Plane K) (i m : ℕ) :=
  MonoAt (face w (wt w (idx i m)) P) i m

def PureCorner (w : Weight) (P : Plane K) (i m : ℕ) (z : K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ faceCol w (wt w (idx i m)) P = Polynomial.C c*(Polynomial.X-Polynomial.C z)^m

theorem pure_corner_zero (hw : w 0 ≠ 0) (h : PureCorner w P i m 0) : MonoCorner w P i m := by
  obtain ⟨c,hc,he⟩ := h
  rw [faceCol,map_zero,sub_zero] at he
  refine ⟨c,hc,?_⟩
  have hh := (show MonoAt (C c * (x K^i * y K^m)) i m from ⟨c,hc,rfl⟩).hom w
  apply profile_injective (homogeneous_face _ _ _) hh (by decide : (1:Fin 2) ≠ 0) hw
  change col _ = col _
  simp [he]

theorem PureCorner.translate (h : PureCorner w P i m z) (hp : CornerBound w P i m)
    (hw : w 0 ≠ 0) (hn : n*w 0 = w 1) :
    CornerBound w (subst (x K) (shiftY n z) P) i m ∧ MonoCorner w (subst (x K) (shiftY n z) P) i m := by
  have hx := isWeightedHomogeneous_X K w 0
  have hv : IsWeightedHomogeneous w (shiftY n z) (w 1) := by
    have hh := (hx.pow n).C_mul z
    rw [nsmul_eq_mul,hn] at hh
    exact (isWeightedHomogeneous_X K w 1).add hh
  have hb := bound_of_homogeneous hv
  refine ⟨hp.subst (bound_x _ _) hb,pure_corner_zero hw ?_⟩
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,?_⟩
  rw [faceCol,hp.face_subst (bound_x _ _) hb,hx.weightedHomogeneousComponent_same,
    hv.weightedHomogeneousComponent_same,col_subst,← show faceCol w (wt w (idx i m)) P =
      col (face w (wt w (idx i m)) P) from rfl,he,Polynomial.mul_comp,Polynomial.C_comp,
    Polynomial.pow_comp,Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp]
  simp [shiftY]

theorem PureCorner.trivial [CharZero K] (h : PureCorner w P i m z) (hm : 0 < m)
    (hd : ¬w 0 ∣ w 1) (hw : w 0 ≠ 0) : MonoCorner w P i m := by
  by_cases hz : z = 0
  · subst z; exact pure_corner_zero hw h
  obtain ⟨c,hc,he⟩ := h
  have hn := coeff_second_power hz hm hc
  rw [← he,faceCol] at hn
  obtain ⟨d,ht,hy⟩ := profile_hit (i := 1) hn
  have hh := (mem_face_iff.mp ht).2
  rw [wt_pair,hy,Nat.cast_sub hm,Nat.cast_one,wt_pair,idx_left,idx_right] at hh
  exact (hd ⟨(d 0:ℤ)-i,by linear_combination -hh⟩).elim

theorem blend_not_dvd (h0 : v 0 = w 0) (h1 : v 1 = w 1-1)
    (hu : 0 < u) (ht : 0 < t) : ¬blend w v u t 0 ∣ blend w v u t 1 := by
  simp only [blend,h0,h1]
  intro hd
  have hh : u+t ∣ t := by
    obtain ⟨a,ha⟩ := hd
    exact ⟨w 1-w 0*a,by linear_combination -ha⟩
  have := Int.le_of_dvd ht hh
  omega

theorem advance_corner [CharZero K] (hp : CornerBound w P i m) (hf : MonoCorner w P i m) (hm : 0 < m)
    (hw : w 0 ≠ 0) (h0 : v 0 = w 0) (h1 : v 1 = w 1-1)
    (ht : ∀ u t : ℤ, 0 < u → 0 < t → CornerBound (blend w v u t) P i m →
      ∃ z : K, PureCorner (blend w v u t) P i m z) : CornerBound v P i m := by
  have hh := (hf.top v).bound
  by_contra hn
  obtain ⟨u,t,hu,ht',hb,d,hd,hlt⟩ := hp.next hh hn
  have he : u*wt w (idx i m)+t*wt v (idx i m) = wt (blend w v u t) (idx i m) := by
    simp only [wt_pair,blend]; ring
  rw [he] at hb hd
  obtain ⟨z,hz⟩ := ht u t hu ht' hb
  have hw' : blend w v u t 0 ≠ 0 := by
    rw [blend,h0,← add_mul]; exact mul_ne_zero (by omega) hw
  have hm' := hz.trivial hm (blend_not_dvd h0 h1 hu ht') hw'
  rw [hm'.eq hd] at hlt
  exact lt_irrefl _ hlt

abbrev Level (w : Weight) (P : Plane K) (m : ℕ) := Bound w P (m*w 1)

abbrev MonoRow (w : Weight) (P : Plane K) (m : ℕ) :=
  MonoAt (face w (m*w 1) P) 0 m

def PureRow (w : Weight) (P : Plane K) (m : ℕ) (z : K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ faceCol w (m*w 1) P = Polynomial.C c*(Polynomial.X-Polynomial.C z)^m

theorem PureRow.translate (h : PureRow w P m z) (hp : Level w P m)
    (hw : w 0 ≠ 0) (hn : n*w 0 = w 1) :
    Level w (subst (x K) (shiftY n z) P) m ∧ MonoRow w (subst (x K) (shiftY n z) P) m := by
  have hh : PureCorner w P 0 m z := by simpa [PureCorner,PureRow,wt_idx] using h
  have hb : CornerBound w P 0 m := by simpa [CornerBound,wt_idx] using hp
  simpa [CornerBound,MonoCorner,wt_idx] using hh.translate hb hw hn

theorem advance [CharZero K] (hp : Level w P m) (hf : MonoRow w P m) (hm : 0 < m)
    (hw : w 0 ≠ 0) (h0 : v 0 = w 0) (h1 : v 1 = w 1-1)
    (ht : ∀ u t : ℤ, 0 < u → 0 < t → Level (blend w v u t) P m →
      ∃ z : K, PureRow (blend w v u t) P m z) : Level v P m := by
  have hb : CornerBound w P 0 m := by simpa [CornerBound,wt_idx] using hp
  have hh : MonoCorner w P 0 m := by simpa [MonoCorner,wt_idx] using hf
  have he : ∀ u t : ℤ, 0 < u → 0 < t → CornerBound (blend w v u t) P 0 m →
      ∃ z : K, PureCorner (blend w v u t) P 0 m z := by
    simpa [CornerBound,PureCorner,PureRow,wt_idx] using ht
  simpa [CornerBound,wt_idx] using advance_corner hb hh hm hw h0 h1 he

end J2
