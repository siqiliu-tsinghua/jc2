module

public import J2.Eleven375.Minor
public import J2.GD.Jet.Amplitude
public import J2.Fourteen23.Translation

/-! # The two angular conditions force the cubic-root minor to vanish -/

@[expose] public section
noncomputable section
namespace J2.Eleven375
open Polynomial Residue Poles
open scoped Classical

open ElevenFive GD Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H T R S : Plane K} {z J a b u v : K} {f g l A B W : K[X]} {i j d w : ℕ}

omit [IsAlgClosed K] [CharZero K] in
theorem dilated (l : K[X]) (d : K) : minor (Good.dilate d l) = minor l*d^12 := by
  simp only [minor,coeff_dilate]
  ring

theorem nonzero (h : Pure f g J) (hl : Jet 1 3 8 f l) : minor l ≠ 0 := by
  obtain ⟨V,hV⟩ := over_prime K (by decide : Nat.Prime 29)
  let E := AlgebraicClosure (ResidueField V)
  let ι := algebraMap (ResidueField V) E
  let φ := ι.comp (residue V)
  obtain ⟨d,F,G,L,_,hF,_,hs⟩ := h.reduce φ
  obtain ⟨a,t,ha,hm⟩ := hs.classify
  obtain ⟨T,hT,ht⟩ := reduced hm
  have hu : IsUnit ((3:ℕ):V) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast]
    exact natCast_nonzero (p := 29) (by decide) (by decide)
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have hj : Jet 1 3 8 (F.map V.subtype) (Good.dilate d l) := by
    rw [hF]
    exact jet_dilate hl d
  have hk := jet_dilate hT a⁻¹
  have hz : Good.dilate a⁻¹ (Good.dilate a (F.map φ)) = F.map φ := by
    ext i
    rw [coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,mul_inv_cancel₀ ha,one_pow,mul_one]
  rw [hz] at hk
  let D := approx 1 3 b F 8
  let c : V := D.coeff 5*D.coeff 7-D.coeff 6*D.coeff 6
  have h₁ : V.subtype c = minor (Good.dilate d l) := by
    unfold c D minor
    rw [map_sub,map_mul,map_mul,approx_coeff _ _ hb hj 5 (by decide),
      approx_coeff _ _ hb hj 7 (by decide),approx_coeff _ _ hb hj 6 (by decide)]
  have h₂ : φ c = minor (Good.dilate a⁻¹ T) := by
    unfold c D minor
    rw [map_sub,map_mul,map_mul,approx_coeff _ _ hb hk 5 (by decide),
      approx_coeff _ _ hb hk 7 (by decide),approx_coeff _ _ hb hk 6 (by decide)]
  intro he
  rw [dilated,he,zero_mul] at h₁
  rw [show c = 0 from Subtype.ext h₁,map_zero,dilated] at h₂
  exact mul_ne_zero ht (pow_ne_zero _ (inv_ne_zero ha)) h₂.symm

omit [IsAlgClosed K] in
theorem amplitude (h : Terminal 3 5 11 3 29 A B f g u J)
    (hl : Jet 1 3 8 f l) (hd : 0 < d) (hd' : d < 8) (hw : 99+3*d=w+111) :
    Amplitude (A^3) (X^w*B^2) (u*l.coeff d) := by
  obtain ⟨c,hc⟩ := Fourteen23.amp (A := A^3) (by rw [natDegree_pow,h.da]; decide)
    (X^w*B^2)
  have he := h.amplitude (by decide) hd (by omega) rfl (by omega) hc (hl.lower (by omega))
  have hu : (u^5)^2/(u^3)^3 = u := (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ h.unit))).mpr
    (by ring)
  rwa [he,hu] at hc

theorem incompatible (h : Terminal 3 5 11 3 29 A B f g u J) (c : K)
    (h₁ : Amplitude (A^3) (X^2*(X^4-C c*X)*B^2) 0)
    (h₂ : Amplitude (A^3) (X*(X^4-C c*X)^2*B^2) 0) : False := by
  obtain ⟨a,ha,he⟩ := h.bracket
  have hx := h.small.low
  have hy := h.large.low
  have hu := theta_le 5 3 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hu
  have hp : Pure f g a := ⟨h.small.base,h.large.base,by omega,by omega,ha,he⟩
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 8 (by decide : 0 < 3) h.jet.base
  have h₅ := amplitude h hl (d := 5) (w := 3) (by decide) (by decide) rfl
  have h₆ := amplitude h hl (d := 6) (w := 6) (by decide) (by decide) rfl
  have h₇ := amplitude h hl (d := 7) (w := 9) (by decide) (by decide) rfl
  have ht := h₆.sub (h₅.scale c)
  have hs := (h₇.sub (h₆.scale (2*c))).add (h₅.scale (c^2))
  have h₃ := (ht.congr (V := X^2*(X^4-C c*X)*B^2) (by ring_nf; exact dvd_zero _)).unique h₁
  have h₄ := (hs.congr (V := X*(X^4-C c*X)^2*B^2)
    (by rw [map_mul,map_ofNat,map_pow]; ring_nf; exact dvd_zero _)).unique h₂
  apply nonzero hp hl
  apply mul_left_cancel₀ h.unit
  unfold minor
  linear_combination l.coeff 5*h₄ + (c*l.coeff 5-l.coeff 6)*h₃

end J2.Eleven375
