module

public import J2.Moment.Ratio

/-! # Sums of mixed numerators in a residue estimate -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Residue

variable {K : Type*} [Field K] {P Q U : Plane K} {E F a b k p : ℕ} {c : ℤ}

/-- The numerator may be a sum of monomials in the source coordinates.
The lower bound tracks contributions from both of their exterior degrees. -/
inductive Fill (P : Plane K) (E F : ℕ) (c : ℤ) : Plane K → Prop
  | term {V : Plane K} (R : Plane K) (u l n d : ℕ)
      (h : Moment.Order P V E d c) (he : F ≤ u+l*E+n*d) :
      Fill P E F c (x K^u * P^l * V^n * R)
  | add {S T : Plane K} : Fill P E F c S → Fill P E F c T → Fill P E F c (S+T)

theorem Fill.centered (h : Fill P E F c Q) (z : K) :
    Fill (center z P) E F c (center z Q) := by
  induction h with
  | term R u l n d h he =>
    simp only [center,map_mul,map_pow,subst_x]
    exact .term _ _ _ _ _ (h.map _) he
  | add _ _ h g => rw [map_add]; exact .add h g

theorem Fill.change (h : Fill P E F c Q) (hc : c ≤ E) (hle : a*k ≤ b*E)
    (hp : Bound (inward a b) P (-((a:ℤ)*k))) :
    Fill (reindex (inward a b) (-((a:ℤ)*k)) 1 P)
      (b*E-a*k) (b*F) (b*c-a) (zoom a b Q) := by
  induction h with
  | @term V R u l n d h he =>
    have hx : zoom a b (x K) = x K^b := subst_x _ _
    have hz := zoom_eq (m := a*k) (by simpa only [Nat.cast_mul] using hp :
      Bound (inward a b) P (-(↑(a*k : ℕ):ℤ)))
    rw [Nat.cast_mul] at hz
    simp only [map_mul,map_pow,hx,hz,mul_pow,← pow_mul,← mul_assoc,← pow_add]
    apply Fill.term _ _ _ _ _ (h.change hc hle hp)
    rw [mul_comm (a*k) l,add_assoc (b*u),← Nat.mul_add,Nat.add_sub_of_le hle]
    simpa only [mul_add,mul_left_comm b l,mul_left_comm b n] using Nat.mul_le_mul_left b he
  | add _ _ h g => rw [map_add]; exact .add h g

theorem Fill.regular [CharZero K] (h : Fill P 0 F c Q) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q := by
  induction h with
  | term R u l n d h he =>
    rw [mul_zero,add_zero,mul_comm n] at he
    apply (pow_dvd_pow _ he).trans
    rw [pow_add,pow_mul]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_right _ _) (pow_dvd_pow_of_dvd
      (h.regular hc hp) _)) _
  | add _ _ h g => exact dvd_add h g

def Packet (P Q : Plane K) (E F : ℕ) (c : ℤ) : Prop :=
  ∃ (U : Plane K) (p D : ℕ), 0 < p ∧ P = U^p ∧ E = p*D ∧ Fill U D F c Q

namespace Packet

theorem centered (h : Packet P Q E F c) (z : K) :
    Packet (center z P) (center z Q) E F c := by
  obtain ⟨U,p,D,hp,rfl,rfl,hs⟩ := h
  rw [map_pow]
  exact ⟨_,_,_,hp,rfl,rfl,hs.centered z⟩

theorem regular [CharZero K] (h : Packet P Q 0 F c) (hc : c ≤ 0)
    (hp : 0 < (border P).natDegree) : x K^F ∣ Q := by
  obtain ⟨U,p,D,hp',rfl,he,hs⟩ := h
  obtain rfl := (Nat.mul_eq_zero.mp he.symm).resolve_left hp'.ne'
  rw [map_pow,Polynomial.natDegree_pow] at hp
  exact hs.regular hc (Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hp; omega))


theorem change (h : Packet P Q E F c) (hs : Starts P k) (hk : 0 < k)
    (hc : c*k ≤ E) (hle : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    Packet (reindex (inward a b) (-((a:ℤ)*k)) 1 P)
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
  exact ⟨_,_,_,hp,rfl,rfl,hj.change h₀ h₁ hu⟩



end Packet

end J2.Octuple363
