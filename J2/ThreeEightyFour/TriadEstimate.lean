module

public import J2.ThreeEightyFour.TriadTrace
public import J2.GD.Positive.Normalize

/-! # Recovering the two-place order bound from a ramified expansion -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Place
variable {p : Place K} {L d₁ : ℤ}
omit [IsAlgClosed K]

theorem order_bound (h : Top (mixed 8 3) P L) (hy : Bound (axis 1) P n) (hz : z ≠ 0) :
    3*(faceCol (mixed 8 3) L P).rootMultiplicity z ≤ n := by
  let F := faceCol (mixed 8 3) L P
  have hw : mixed 8 3 0 ≠ 0 := by decide
  obtain ⟨t,ht,he,hd⟩ := h.faceCol_term hw
  have hs : GD.Supported 3 F.natDegree F := by
    intro i hi
    obtain ⟨m,hm,hm'⟩ := profile_hit (i := 1) hi
    obtain ⟨_,hv⟩ := mem_face_iff.mp hm
    rw [wt_mixed] at hv he
    change t 1 = F.natDegree at hd
    unfold Nat.ModEq
    omega
  obtain ⟨A,hA⟩ := hs.orbits (by decide) (h.faceCol_ne hw)
  have hde : F.natDegree ≤ n := by
    have hh := hy _ ht
    rw [wt_axis] at hh
    exact hd ▸ Nat.cast_le.mp hh
  have hu := hA.total
  have ho := order_le_degree A (z^3)
  change 3*F.rootMultiplicity z ≤ n
  rw [hA.order hz]
  omega

omit [CharZero K] in
theorem initial (p : Place K) (h : Top (mixed 8 3) (translateX p.a P) L) :
    Starts (p.move (reindex (mixed 8 3) L 1 (translateX p.a P)))
      ((faceCol (mixed 8 3) L (translateX p.a P)).rootMultiplicity p.z) := by
  have hn := h.faceCol_ne (show mixed 8 3 0 ≠ 0 by decide)
  apply Starts.shift _ (by simp [shiftY])
  rw [center]
  constructor
  · rw [border_subst,h.bound.border_reindex]
    simpa only [map_add,border_y,border_C,Ne,comp_X_add_C_eq_zero_iff] using! hn
  rw [border_subst,h.bound.border_reindex,map_add,border_y,border_C,
    rootMultiplicity_eq_natTrailingDegree]
  rfl

omit [CharZero K] in
theorem Trace.contact (h : p.Trace P d₁ f g) (ht : Top (mixed 8 3) (translateX p.a P) L) :
    2*L+d₁ ≤ 3*((faceCol (mixed 8 3) L (translateX p.a P)).rootMultiplicity p.z:ℤ) := by
  let n := (faceCol (mixed 8 3) L (translateX p.a P)).rootMultiplicity p.z
  let R := p.move (reindex (mixed 8 3) L 1 (translateX p.a P))
  have hn : entry R 0 n ≠ 0 := MvPolynomial.mem_support_iff.mp (p.initial ht).mem
  obtain ⟨M,i,S,hb,hi,he,_,_⟩ := h
  have hle := ht.le hb
  rw [window_raise ht.bound hle] at he
  let r := 2*(M-L).toNat
  have hv : entry (x K^r * p.window L P) (2*0+3*n+r) n ≠ 0 := by
    rw [← slice_coeff,slice_x_pow_mul,coeff_X_pow_mul, slice_coeff]
    exact ne_of_eq_of_ne (entry_zoom 3 (by decide : 0 < 2) R 0 n) hn
  change x K^r * p.window L P = _ at he
  rw [he] at hv
  change _ ≤ 3*(n:ℤ)
  by_contra! hbad
  exact hv (entry_x_pow_mul (by unfold r; omega) S n)

theorem Trace.estimate (h : p.Trace P d₁ f g) (hz : p.z ≠ 0)
    (hy : Bound (axis 1) P (↑n)) (hr : 6*(i:ℤ) ≤ 16*n+d₁-3*(↑(n/3:ℕ):ℤ)+5) :
    X^i ∣ (slice P n).comp (X+C p.a) := by
  rw [← slice_translateX]
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [slice_coeff]
  by_contra hn
  have hm : idx j n ∈ (translateX p.a P).support := MvPolynomial.mem_support_iff.mpr hn
  obtain ⟨L,ht⟩ := top_exists (mixed 8 3)
    (MvPolynomial.support_nonempty.mp ⟨_,hm⟩)
  have hd := order_bound ht (hy.translateX_y p.a) hz
  have hv := h.contact ht
  have he := ht.bound _ hm
  rw [wt_mixed,idx_left,idx_right] at he
  omega

end Place

end J2.ThreeEightyFour.Triad
