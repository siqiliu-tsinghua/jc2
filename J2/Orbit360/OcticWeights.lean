module

public import J2.Orbit360.Weights
public import J2.DoubleSix.Quad
public import J2.Residue.ScaleZero

/-! # Quadratic coordinates on the octic column -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open DoubleSix

def test (γ δ : K) : Plane K :=
  y K + MvPolynomial.C γ*x K^2*(y K+MvPolynomial.C δ)^2

def raw (γ δ : K) : Plane K :=
  y K-MvPolynomial.C δ+MvPolynomial.C γ*x K^2*y K^2

def probe (z a δ : K) (l : ℕ) : Plane K :=
  (MvPolynomial.C (2*z)⁻¹ * quad z a δ)^l

theorem probe_test (z a δ : K) (l : ℕ) : WeightTest (probe z a δ l) (l*2) := by
  have h := (WeightTest.const (2*z)⁻¹).mul (quad_test z a δ)
  exact ⟨by rw [Nat.cast_mul]; exact h.level.pow _,h.parity.pow _⟩

theorem raw_center (γ δ : K) : center δ (raw γ δ) = test γ δ := by
  simp only [raw,test,center,subst_y,subst_C,subst_x,map_add,map_mul,map_pow,map_sub,
    add_sub_cancel_right]

theorem reweight (hv : AtIndex P (G^l*Q^q) m N i 0) (hm : 0 < m)
    (ha : a ≠ 0) (b δ : K) :
    AtIndex (center δ (MvPolynomial.C a*P))
      ((center δ G)^l*(center δ (MvPolynomial.C b*Q))^q) m N i 0 := by
  obtain ⟨B,R,h,h₀⟩ := hv.scale_zero ha (b^q)
  convert (show AtIndex (center δ (MvPolynomial.C a*P))
    (center δ (MvPolynomial.C (b^q)*(G^l*Q^q))) m N i 0 from
      ⟨_,_,h.shift _,(shift_entry h.low hm _ i).trans h₀⟩) using 1
  simp only [map_mul,map_pow,mul_pow]
  ring

variable [CharZero K]

theorem zoom_probe (hz : z ≠ 0) (a δ : K) (l : ℕ) :
    zoom 2 1 (subst (x K) (shiftY 1 a) (center z (probe z a δ l))) =
      x K^(l*2) * raw (2*z)⁻¹ δ ^ l := by
  have hn : 2*z ≠ 0 := mul_ne_zero (by norm_num) hz
  have he := congrArg (MvPolynomial.C (σ := Fin 2)) (inv_mul_cancel₀ hn)
  simp only [map_mul,map_one,map_ofNat] at he
  simp only [probe,quad,center,zoom,subst_y,subst_C,subst_x,map_add,map_mul,map_pow,
    map_sub,map_ofNat,shiftY,raw,pow_one]
  rw [mul_comm l, pow_mul,← mul_pow]
  apply congrArg (·^l)
  linear_combination (y K-MvPolynomial.C δ)*x K^2*he

variable [IsAlgClosed K]

theorem Mother.backward (h : Mother 8 P Q f J z)
    (hp : Level (dir 1 1) P 54) (hq : Level (dir 1 1) Q 72)
    (hg : WeightTest G 4) :
    Value (center z Q) (center z (G*P^2)) 32 1024 43 0 := by
  have hm : MonicY Q 72 := ⟨hq.axis_of_level (by decide),
    Double.monic_slice (n := 4) (m := 18) (γ := 1) hq h.second h.monic h.degree⟩
  obtain ⟨R,t⟩ := table (γ := 1) (n := 112) hm (by decide) (by decide)
    (by simpa [Level] using hq) ((hg.level.mul (hp.pow 2)).mono (by decide))
  have hz : entry R 43 (72-1) = 0 := by
    by_contra hh
    have := t.numerator _ (MvPolynomial.mem_support_iff.mpr hh)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  have hv : PowerSource Q (G*P^2) 72 (54*2) 7 :=
    ⟨P,54,2,dvd_mul_left _ _,rfl,by simpa using h.source.swap⟩
  refine Cover.orbit_zero (r := 4) (m := 18) (t.forward 1024) h.second h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.fixed]; decide)) (by decide)
    (TwoForty.First.character h.parityQ)
    (TwoForty.First.character (hg.parity.mul (h.parityP.pow 2)))
    (by decide) (a := 1) (by decide) (by decide) (by decide) (by decide)
    h.nz (h.heavy _ rfl) h.heavy ?_ hz
  intro u hu hu' v
  obtain ⟨_,_,hh⟩ := h.light
  have ht := (hh _ hu').resolve_right (by simp)
  rintro ⟨_,_,hr,hb,hh⟩
  by_contra hn'
  have hs : RationalSource Q (G*P^2) 72 108 7 := by simpa using hv.denominator (p := 1) (by decide)
  have h₁ := hr.rational_weight (Nat.mul_pos (by decide) hu) hb (by decide)
    (hh.trans_ne hn') (hs.centered u) (by omega)
  omega

end J2.Orbit360
