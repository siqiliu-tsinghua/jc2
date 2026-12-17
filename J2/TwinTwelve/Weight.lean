module

public import J2.TwinTwelve.Lag

/-! # A quartic weight through the first two translations at all four sixfold points -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}
    {B R G W T : Plane K} {v w α β : K} {i j k l d e n : ℕ}

/-- The additional multiplier may be arbitrary. This allows independent
choices at the two conjugate roots. -/
def Absorbs (P Q : Plane K) (a : K) (W : Plane K) (i : ℕ) : Prop :=
  ∀ {G : Plane K} {v : K}, Value (center a P) (center a ((W*G)*Q)) 24 320 i v → v = 0

def Quiet (P Q G : Plane K) (a : K) (i : ℕ) : Prop :=
  ∀ t : K, t^2 = a^2 → Silent P (G*Q) 2 12 320 i t

def flipY := subst (MvPolynomial.C (-1:K)*x K) (MvPolynomial.C (-1:K)*y K)

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.flip (h : Frame P Q f a b J) : flipY P = P ∧ flipY Q = Q := by
  have h₁ : Character 1 2 0 P := h.left.grid.character (by decide) (by decide) (by decide)
  have h₂ : Character 1 2 0 Q := h.right.grid.character (by decide) (by decide) (by decide)
  have he : (-1:K)^2 = 1 := by simp
  simpa only [dilate,pow_one,pow_zero,inv_one,map_one,one_mul,flipY] using
    And.intro (h₁ _ he) (h₂ _ he)

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.quiet (h : Frame P Q f a b J) (hw : Absorbs P Q a W i)
    (hd : W ∣ G) (hm : W ∣ flipY G) : Quiet P Q G a i := by
  intro t ht v hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|ht'
  · obtain ⟨G,rfl⟩ := hd
    exact hw hv
  rw [ht',← neg_one_mul a] at hv
  let u := (-1:K)/(-1)^i
  have he : u*(-1)^i = 1*(-1) := by
    rw [one_mul]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hs := hv.scale (by decide) (neg_ne_zero.mpr one_ne_zero) one_ne_zero he
  rw [scale_center,scale_center,dilate,dilate,map_one,one_mul] at hs
  change Value (center a (flipY P)) (center a (MvPolynomial.C u*flipY (G*Q))) _ _ _ _ at hs
  obtain ⟨V,hV⟩ := hm
  rw [h.flip.1,map_mul flipY,h.flip.2,hV,← mul_assoc,mul_left_comm (MvPolynomial.C u) W] at hs
  exact hw hs

def ray (a z α : K) : Plane K :=
  y K+(-MvPolynomial.C a-MvPolynomial.C z*x K-MvPolynomial.C α*x K^2)

def strip (z α : K) : Plane K := y K-MvPolynomial.C z-MvPolynomial.C α*x K

omit [CharZero K] [IsAlgClosed K] in
theorem ray_zoom (a z α : K) :
    test 1 1 a 0 0 (ray a z α) = x K*strip z α := by
  simp [test,ray,strip]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem strip_zoom (z α : K) (T : Plane K) : x K^4 ∣ test 5 2 z α T (strip z α) := by
  refine ⟨x K*y K+T,?_⟩
  simp [test,strip]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem ray_flip (a z α : K) : flipY (ray (-a) z (-α)) = -ray a z α := by
  simp [flipY,ray]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem ray_monic (a z α : K) : MonicY (ray a z α) 1 := by
  have hy : MonicY (y K) 1 :=
    ⟨by simpa using bound_y_pow K 1,by simpa using slice_y_pow (K := K) 1 1⟩
  have hx : Bound (axis 1) (x K) 0 := bound_x _ _
  rw [ray,← map_neg]
  exact hy.add (((bound_C (axis 1) (-a)).sub (hx.C_mul z)).sub ((hx.pow 2).C_mul α))
    (by decide)

namespace Halves

variable (s : Halves (center a P) (center a Q) H z w)
    (h : Frame P Q f a b J)
include s h

theorem weights : ∃ W, MonicY W 4 ∧ (border W).eval 0 ≠ 0 ∧ Quiet P Q W a 35 ∧
    (∀ i ≤ 31, Absorbs P Q a 1 i) ∧ (∀ i ≤ 32, Absorbs P Q a (ray a 0 0) i) := by
  have hc := h.face.chart (h.roots _ rfl) (by decide)
  obtain ⟨_,_,_,_,hz⟩ := six (hc.child s.tie s.cut s.split z s.first (by decide))
  obtain ⟨_,_,_,_,hw⟩ := six (hc.child s.tie s.cut s.split w s.second (by decide))
  obtain ⟨α,T,hT⟩ := hz.path.carry
  obtain ⟨β,U,hU⟩ := hw.path.carry
  let D := ray a z α*ray a w β
  let E := ray (-a) z (-α)*ray (-a) w (-β)
  have ha : Absorbs P Q a D 35 := by
    intro G v hv
    let L := test 1 1 a 0 0 G
    have he : test 1 1 a 0 0 (D*G) = x K^2*(strip z α*strip w β*L) := by
      unfold D L
      rw [map_mul,map_mul,ray_zoom,ray_zoom]
      ring
    refine s.quiet hv he (by decide) (e := 2) (by decide) (by decide) ?_ ?_
    · intro j t hj hv'
      apply hz.quiet hT hv' (e := 4) _ (by decide) (by omega)
      rw [map_mul,map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (strip_zoom _ _ _) _) _
    intro j t hj hv'
    apply hw.quiet hU hv' (e := 4) _ (by decide) (by omega)
    rw [map_mul,map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (strip_zoom _ _ _) _) _
  refine ⟨D*E,((ray_monic _ _ _).mul (ray_monic _ _ _)).mul
    ((ray_monic _ _ _).mul (ray_monic _ _ _)),?_,h.quiet ha (dvd_mul_right _ _) ?_,?_,?_⟩
  · simp [D,E,ray,h.ne]
  · have hf : flipY E = D := by unfold E D; rw [map_mul,ray_flip,ray_flip,neg_mul_neg]
    rw [map_mul,hf]
    exact dvd_mul_left _ _
  · intro i hi G v hv
    refine s.quiet hv (d := 0) (W := test 1 1 a 0 0 G) (by simp) (by decide)
      (e := 0) (by omega) (by decide) ?_ ?_
    · intro j t hj hv'
      exact hz.quiet hT hv' (e := 0) (by simp) (by decide) (by omega)
    intro j t hj hv'
    exact hw.quiet hU hv' (e := 0) (by simp) (by decide) (by omega)
  intro i hi G v hv
  refine s.quiet hv (d := 1) (W := strip 0 0*test 1 1 a 0 0 G)
    (by rw [map_mul,ray_zoom,pow_one,mul_assoc]) (by decide)
    (e := 0) (by omega) (by decide) ?_ ?_
  · intro j t hj hv'
    exact hz.quiet hT hv' (e := 0) (by simp) (by decide) (by omega)
  intro j t hj hv'
  exact hw.quiet hU hv' (e := 0) (by simp) (by decide) (by omega)

end Halves

end J2.TwinTwelve
