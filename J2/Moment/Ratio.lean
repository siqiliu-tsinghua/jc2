module

public import J2.Moment.Source
public import J2.Residue.Rational

/-! # Powers in both arguments with only a lower bound on the Jacobian order -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q U : Plane K} {E F a b k p : ℕ} {c : ℤ}

/-- Source data for a fraction with positive powers in both coordinates.
The denominator and its exterior degree are raised by the same factor. -/
def Ratio (P Q : Plane K) (E F : ℕ) (c : ℤ) : Prop :=
  ∃ (U : Plane K) (p D : ℕ), 0 < p ∧ P = U^p ∧ E = p*D ∧ Power U Q D F c

theorem Power.denominator (h : Power P Q E F c) (hp : 0 < p) :
    Ratio (P^p) Q (p*E) F c := ⟨P,p,E,hp,rfl,rfl,h⟩

theorem Power.as_ratio (h : Power P Q E F c) : Ratio P Q E F c := by
  simpa only [pow_one,one_mul] using h.denominator (by decide : 0 < 1)

namespace Ratio

theorem multiply (h : Ratio P Q E F c) (L : Plane K) :
    Ratio P (L*Q) E F c := by
  obtain ⟨U,p,D,hp,rfl,rfl,V,d,n,hd,hf,hg⟩ := h
  exact ⟨U,p,D,hp,rfl,rfl,V,d,n,dvd_mul_of_dvd_right hd _,hf,hg⟩

theorem centered (h : Ratio P Q E F c) (z : K) :
    Ratio (center z P) (center z Q) E F c := by
  obtain ⟨U,p,D,hp,rfl,rfl,hs⟩ := h
  rw [map_pow]
  exact (hs.centered z).denominator hp

theorem regular [CharZero K] (h : Ratio P Q 0 F c) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q := by
  obtain ⟨U,p,D,hp',rfl,he,hs⟩ := h
  obtain rfl := (Nat.mul_eq_zero.mp he.symm).resolve_left hp'.ne'
  rw [map_pow,Polynomial.natDegree_pow] at hp
  exact hs.regular hc (Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hp; omega))

/-- At a pole of a power, the full multiplicity is divisible by the exponent.
After dividing the inward bound, the original pair admits the same zoom. -/
theorem change (h : Ratio P Q E F c) (hs : Starts P k) (hk : 0 < k)
    (hc : c*k ≤ E) (hle : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    Ratio (reindex (inward a b) (-((a:ℤ)*k)) 1 P)
      (zoom a b Q) (b*E-a*k) (b*F) (b*c-a) := by
  obtain ⟨U,p,D,hp,rfl,rfl,hj⟩ := h
  have hn : border U ≠ 0 := by
    intro he
    exact hs.ne (by rw [map_pow,he,zero_pow hp.ne'])
  let l := (border U).natTrailingDegree
  have he : p*l = k := (trailing_pow _ hn _).symm.trans ((map_pow border U p) ▸ hs.ord)
  subst k
  have hl : 0 < l := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  have h₀ : c ≤ D := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm] at hc
    simpa using less_count (le_of_mul_le_mul_left hc (Int.natCast_pos.mpr hp)) hl
  rw [mul_left_comm a,mul_left_comm b] at hle
  have h₁ := Nat.le_of_mul_le_mul_left hle hp
  rw [show -((a:ℤ)*↑(p*l:ℕ)) = (p:ℤ)*(-(a*l)) by push_cast; ring] at hw ⊢
  have hu := RationalSource.unpower hp hw
  rw [hu.reindex_pow,mul_left_comm b,mul_left_comm a,← Nat.mul_sub]
  exact (hj.change h₀ h₁ hu).denominator hp


end Ratio

end J2.Moment
