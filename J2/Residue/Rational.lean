module

public import J2.Residue.PowerEquality

/-! # Local source data for residues of Qᵖ/Pᵈ -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q U : Plane K} {E F a b k p : ℕ} {c : ℤ}

/-- Source data for a fraction with positive powers in both coordinates.
The denominator and its exterior degree are raised by the same factor. -/
def RationalSource (P Q : Plane K) (E F : ℕ) (c : ℤ) : Prop :=
  ∃ (U : Plane K) (p D : ℕ), 0 < p ∧ P = U^p ∧ E = p*D ∧ PowerSource U Q D F c

theorem PowerSource.denominator (h : PowerSource P Q E F c) (hp : 0 < p) :
    RationalSource (P^p) Q (p*E) F c := ⟨P,p,E,hp,rfl,rfl,h⟩

namespace RationalSource

theorem centered (h : RationalSource P Q E F c) (z : K) :
    RationalSource (center z P) (center z Q) E F c := by
  obtain ⟨U,p,D,hp,rfl,rfl,hs⟩ := h
  rw [map_pow]
  exact (hs.centered z).denominator hp

theorem regular [CharZero K] (h : RationalSource P Q 0 F c) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q := by
  obtain ⟨U,p,D,hp',rfl,he,hs⟩ := h
  obtain rfl := (Nat.mul_eq_zero.mp he.symm).resolve_left hp'.ne'
  rw [map_pow,Polynomial.natDegree_pow] at hp
  exact hs.regular hc (Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hp; omega))

theorem unpower {w : Weight} {t : ℤ} (hp : 0 < p)
    (hb : Bound w (U^p) (p*t)) : Bound w U t := by
  by_cases hn : U = 0
  · simp [hn,Bound]
  obtain ⟨i,hi⟩ := top_exists w hn
  exact hi.bound.mono (le_of_mul_le_mul_left ((hi.pow p).le hb) (Int.natCast_pos.mpr hp))

/-- At a pole of a power, the full multiplicity is divisible by the exponent.
After dividing the inward bound, the original pair admits the same zoom. -/
theorem change (h : RationalSource P Q E F c) (hs : Starts P k) (hk : 0 < k)
    (hc : c*k ≤ E) (hle : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    RationalSource (reindex (inward a b) (-((a:ℤ)*k)) 1 P)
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
  have hu := unpower hp hw
  rw [hu.reindex_pow,mul_left_comm b,mul_left_comm a,← Nat.mul_sub]
  exact (hj.change h₀ h₁ hu).denominator hp

end RationalSource

end J2.Residue
