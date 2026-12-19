module

public import J2.ThreeEightyFour.TriadExpansion

/-! # A single cubic coordinate at the two horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

/-- The combination regular at both ends where W has order −4. -/
def cubic (b u : K) (f g : K[X]) :=
  along (base b)^2 * W b f^3 + MvPolynomial.C u * along (base b) * W b f - along g

structure Anchor (p : Place K) (b d u : K) (g : K[X]) : Prop where
  root : Root b p.a d
  dn : d ≠ 0
  zn : p.z ≠ 0
  cancel : u + 3*d^5*p.z*p.e = 0
  value : g.eval p.a = d^8*p.z^3

namespace Place
omit [CharZero K] [IsAlgClosed K]
variable {p : Place K}

def speed (p : Place K) (d : K) := 3*d^8*p.z^2
def bend (p : Place K) (d : K) (f : K[X]) := -3*d^6*p.z^2*f.eval p.a

private theorem truncate {R : Type*} [CommRing R] (t d e z w y : R) (ht : t^5 = 0) :
    d^2*(d^2*(z+e*t^2+t^3*y)-t^4*w)^3 +
      t^2*(-(3*d^5*z*e)*d*(d^2*(z+e*t^2+t^3*y)-t^4*w)) - d^8*z^3 =
    t^3*(3*d^8*z^2*y+t*(-3*d^6*z^2*w)) := by
  have h (n : ℕ) (hn : 5 ≤ n) : t^n = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,ht,zero_mul]
  ring_nf
  simp [ht,h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide)]

theorem view_cubic (h : Root b p.a d) (u : K) (f g : K[X]) :
    ∃ R T, let H := p.wave d (MvPolynomial.C (f.eval p.a)+x K^6*R)
           p.View (cubic b u f g) 0
             (E d^2*H^3+x K^2*(MvPolynomial.C u * E d * H) -
               (MvPolynomial.C (g.eval p.a)+x K^6*T)) := by
  obtain ⟨R,hr⟩ := view_W h f
  obtain ⟨T,ht⟩ := p.view_along g
  have ha : p.View _ 0 _ := ((view_D h).pow 2).mul (hr.pow 3)
  have hb : p.View _ (-1) _ := ((p.view_C u).mul (view_D h)).mul hr
  exact ⟨R,T,(ha.add (hb.raise (by decide : (-1:ℤ) ≤ 0))).sub ht⟩

theorem trace_cubic (h : Anchor p b d u g) (f : K[X]) :
    p.Trace (cubic b u f g) 3 (C (p.speed d)*X) (C (p.bend d f)) := by
  obtain ⟨R,T,hr⟩ := view_cubic h.root u f g
  dsimp only at hr
  have hc : x K^5 ∣ p.window 0 (cubic b u f g) - x K^3*
      (MvPolynomial.C (p.speed d)*y K+x K*MvPolynomial.C (p.bend d f)) := by
    let I : Ideal (Plane K) := Ideal.span {x K^5}
    let φ := Ideal.Quotient.mk I
    have hs : φ (x K)^5 = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hs' : φ (x K)^6 = 0 := by rw [pow_succ,hs,zero_mul]
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,hr.value,h.value,
      eq_neg_of_add_eq_zero_left h.cancel]
    change φ (_ - _) = 0
    rw [map_sub,sub_eq_zero]
    simp only [wave,E,speed,bend,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,
      hs',zero_mul,zero_add,add_zero]
    exact truncate _ (φ (MvPolynomial.C d)) (φ (MvPolynomial.C p.e)) (φ (MvPolynomial.C p.z))
      (φ (MvPolynomial.C (f.eval p.a))) (φ (y K)) hs
  obtain ⟨L,hl⟩ := hc
  refine ⟨0,3,MvPolynomial.C (p.speed d)*y K+x K*MvPolynomial.C (p.bend d f)+x K^2*L,
    hr.bound,by decide,?_,by simp,by simp [first]⟩
  rw [sub_eq_iff_eq_add.mp hl]
  ring

end Place

end J2.ThreeEightyFour.Triad
