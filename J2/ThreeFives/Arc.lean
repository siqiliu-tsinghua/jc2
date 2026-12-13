module

public import J2.ThreeFives.Density

/-! # An arc of order three above the original axis -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Residue Cover TwoRoots

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K} {n m : ℕ}
    {b : K}

def unit (L b : K) := C (-L)+x K*(C b+x K*y K)
def arc (L b : K) := x K*unit L b
def ordinate (L b d : K) := arc L b*(unit L b-C d)
def tilt (a c L b d : K) := C c+C a*ordinate L b d
def mult (a c L b d : K) := 1+arc L b*tilt a c L b d
def factor (a c L b d : K) := mult a c L b d*(unit L b-C d)+C d

def secondTerm (L d c : K) := -c*L*(L+d)

def Trace (U : Plane K) (e : ℕ) (L b d : K) : Prop :=
  ∃ p, OnAxis (embed K (arc L b)^e *
    atPair (base K) (embed K (arc L b))⁻¹ (X₀ K)⁻¹ (unbend d U)) p

theorem unit_zero (L b : K) : border (unit L b) = Polynomial.C (-L) := by simp [unit,border_x]
theorem mult_zero (a c L b d : K) : border (mult a c L b d) = 1 := by simp [mult,arc,border_x]
theorem factor_zero (a c L b d : K) :
    border (factor a c L b d) = Polynomial.C (-L) := by simp [factor,mult_zero,unit_zero]

theorem unit_ne (hl : L ≠ 0) (b : K) : embed K (unit L b) ≠ 0 :=
  (OnAxis.poly _).ne (by rw [unit_zero]; simpa using hl)

theorem arc_ne (hl : L ≠ 0) (b : K) : embed K (arc L b) ≠ 0 := by
  rw [arc,map_mul]
  exact mul_ne_zero (sx_ne K) (unit_ne hl b)

theorem factor_ne (hl : L ≠ 0) (a c b d : K) : embed K (factor a c L b d) ≠ 0 :=
  (OnAxis.poly _).ne (by rw [factor_zero]; simpa using hl)

theorem mult_ne (a c L b d : K) : embed K (mult a c L b d) ≠ 0 :=
  (OnAxis.poly _).ne (by rw [mult_zero]; exact one_ne_zero)

theorem factor_two (h : b = secondTerm L d c) (a : K) :
    ∃ W, factor a c L b d+C L = x K^2*W := by
  let S := C b+x K*y K+unit L b*tilt a c L b d*(unit L b-C d)
  have hb : border S = 0 := by
    simp [S,tilt,ordinate,arc,unit_zero,border_x,h,secondTerm]
    ring
  obtain ⟨W,hW⟩ := x_dvd hb
  refine ⟨W,?_⟩
  rw [sq,mul_assoc,← hW]
  simp only [S,factor,mult,arc,unit,map_neg]
  ring

abbrev pos (a c L b d : K) := embed K (mult a c L b d)/embed K (arc L b)
abbrev speed (a c L b d : K) := embed K (mult a c L b d)*embed K (factor a c L b d) /
  embed K (unit L b)

theorem pos_ne (hl : L ≠ 0) (a c b d : K) : pos a c L b d ≠ 0 :=
  div_ne_zero (mult_ne a c L b d) (arc_ne hl b)

theorem initial (hl : L ≠ 0) (a c b d : K) :
    OnAxis (speed a c L b d) (Polynomial.C 1) := by
  have hu : OnAxis (embed K (unit L b)) (Polynomial.C (-L)) := by
    rw [← unit_zero L b]; exact OnAxis.poly _
  have hm := ((OnAxis.poly (mult a c L b d)).mul (OnAxis.poly (factor a c L b d))).mul
    (hu.inv (neg_ne_zero.mpr hl))
  rw [mult_zero,factor_zero,one_mul,← map_mul Polynomial.C,mul_inv_cancel₀ (neg_ne_zero.mpr hl)] at hm
  rw [speed,div_eq_mul_inv]
  exact hm

theorem arc_line (hl : L ≠ 0) (a c b d : K) :
    atPair (base K) (embed K (ordinate L b d)) (embed K (arc L b))⁻¹ (line a c) =
      pos a c L b d := by
  rw [line,map_add,map_add,map_mul,at_y,at_C,at_C,at_x,pos,mult,tilt,map_add,map_one,map_mul,
    map_add,map_mul]
  simp only [base,RingHom.comp_apply]
  have := arc_ne hl b
  field_simp
  ring

theorem arc_factor (hl : L ≠ 0) (a c b d : K) :
    pos a c L b d*embed K (ordinate L b d)+base K d = embed K (factor a c L b d) := by
  simp only [pos,ordinate,factor,map_add,map_mul,map_sub,base,RingHom.comp_apply]
  have := arc_ne hl b
  field_simp

theorem arc_speed (a c L b d : K) :
    pos a c L b d*embed K (factor a c L b d) = (X₀ K)⁻¹*speed a c L b d := by
  rw [pos,arc,map_mul,speed,mul_div_assoc]
  simp only [X₀,div_eq_mul_inv,mul_inv_rev]
  ring

theorem unbend_at {M : Type*} [Field M] (hp : Triangle P e) (d : K) (f : K →+* M)
    {A : M} (ha : A ≠ 0) (B : M) :
    A^e*atPair f A⁻¹ B (unbend d (flip 2 e P)) = atPair f (A*(A*B-f d)) A⁻¹ P := by
  rw [unbend,at_subst,at_x,at_flip hp.flip_bound _ (inv_ne_zero ha),shiftY,map_add,map_mul,
    map_pow,at_y,at_C,at_x,map_neg,pow_one,inv_pow,inv_pow,inv_inv,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ ha),one_mul]
  congr 2
  field_simp
  ring

theorem Side.trace (h : Side P (e*8) L d) (hl : L ≠ 0)
    (hb : b = secondTerm L d c) (hp : Triangle (skew a c (chart (e*8) d P)) e) :
    Trace (flip 2 e (skew a c (chart (e*8) d P))) e L b d := by
  have ho : embed K (arc L b)*(X₀ K)⁻¹ = embed K (unit L b) := by
    rw [arc,map_mul,mul_right_comm]
    change X₀ K*(X₀ K)⁻¹*_ = _
    rw [mul_inv_cancel₀ (sx_ne K),one_mul]
  have hv := arc_factor hl a c b d
  have hh := h.at_origin (base K) (pos_ne hl a c b d)
    (b := embed K (ordinate L b d)) (by rw [hv]; exact factor_ne hl a c b d)
  rw [hv,arc_speed] at hh
  obtain ⟨W,hW⟩ := factor_two hb a
  have hw : embed K (factor a c L b d)+base K L = X₀ K^2*embed K W := by
    simpa only [X₀,base,RingHom.comp_apply,map_add,map_mul,map_pow] using congrArg (embed K) hW
  rw [hw] at hh
  have hm := initial hl a c b d
  have hm' : OnAxis (speed a c L b d) (border (1:Plane K)) := by simpa using hm
  have ht := OnAxis.probe h.axis_low hm' (OnAxis.poly W)
  rw [readRat,dir_zero,dir_one,zpow_neg_one,neg_neg,zpow_ofNat,zpow_natCast] at ht
  change OnAxis (X₀ K^(e*8) * atPair (base K) ((X₀ K)⁻¹*speed a c L b d)
    (X₀ K^2*embed K W) _) _ at ht
  rw [hh,mul_pow,← mul_assoc,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ (sx_ne K),one_pow,one_mul] at ht
  have hu := ht.mul ((hm.inv one_ne_zero).pow (e*8))
  have hn := hm.ne (by simp)
  rw [inv_pow,mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ hn),one_mul] at hu
  unfold Trace
  rw [unbend_at hp _ _ (arc_ne hl b),ho,
    show embed K (arc L b)*(embed K (unit L b)-base K d) = embed K (ordinate L b d) by
      rw [ordinate,map_mul,map_sub]; rfl,skew,at_subst,arc_line hl,at_x]
  exact ⟨_,hu⟩

structure Model (U V : Plane K) (r s : ℕ) (a c L d J : K) : Prop where
  left : Rect U r d
  right : Rect V s d
  first : Trace U r L (secondTerm L d c) d
  second : Trace V s L (secondTerm L d c) d
  ln : L ≠ 0
  an : a ≠ 0
  jn : J ≠ 0
  source : localJac r s U V = C J*density a c d

theorem Frame.model [CharZero K] (h : Frame P Q r s L d z t J) (hrs : r+s = 7) :
    Model (flip 2 r (sector r d z t P)) (flip 2 s (sector s d z t Q)) r s
      (slope z) (offset z t) L d (-(J/3)) := by
  have hp := h.left.triangle h.zn
  have hq := h.right.triangle h.zn
  obtain ⟨T,hT⟩ := pad_exists h.left.toSide (slope z) (offset z t)
  obtain ⟨U,hU⟩ := pad_exists h.right.toSide (slope z) (offset z t)
  exact ⟨hp.rect hT,hq.rect hU,h.left.trace h.ln rfl hp,h.right.trace h.ln rfl hq,h.ln,
    slope_ne h.zn,neg_ne_zero.mpr (div_ne_zero h.jn (by norm_num)),
    by rw [map_neg,h.source hrs]⟩

theorem model [CharZero K] [IsAlgClosed K] {H : Plane K}
    (h : Branch P Q H z 56 r s 40 16 8 3 8 5 5) (hrs : r+s = 7) :
    ∃ (U V : Plane K) (a c L d J : K), Model U V r s a c L d J := by
  obtain ⟨U,V,_,_,_,_,_,g⟩ := frame h hrs
  exact ⟨_,_,_,_,_,_,_,g.model hrs⟩

end J2.ThreeFives
