module

public import J2.SevenOrbit.TwoCenters
public import J2.SevenOrbit.Model
public import J2.SevenOrbit.Width
public import J2.Residue.PowerEquality

/-! # The 32 horizontal orders give a triangle of total degree 128 at infinity -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : Polynomial K}
  {J z α β : K} {A : ℤ} {k : ℕ}
variable {a b c w : K}

theorem index_x {ω : Weight} {D : ℤ} {n : ℕ} (h : (D-k*ω 0).toNat = n) :
    reindex ω D 1 (x K^k) = x K^n := by
  rw [show x K^k = MvPolynomial.monomial (idx k 0) 1 by rw [monomial_pair]; simp,
    reindex_term,wt_pair,idx_left,idx_right,Nat.cast_zero,zero_mul,add_zero,h]
  simp

def backLeft (a : K) (P : Plane K) := P + MvPolynomial.C a*x K^32

def backRight (b c : K) (P Q : Plane K) :=
  Q - MvPolynomial.C b*(x K^16*P) - MvPolynomial.C c*x K^48

def delta (a b c : K) (P Q : Plane K) :=
  backRight b c P Q ^ 2 - backLeft a P ^ 3

theorem reverse_left (hp : Bound (dir 2 1) P 64) (a : K) :
    Bound (dir 2 1) (leftShift a P) 64 ∧
    retreat 1 2 64 (leftShift a P) = backLeft a (retreat 1 2 64 P) := by
  refine ⟨hp.add ((((bound_x K _).pow 16).C_mul a).mono (by decide)),?_⟩
  rw [leftShift,backLeft,retreat,map_add,reindex_C_mul,index_x (n := 32) (by decide)]
  rfl

theorem reverse_right (hp : Bound (dir 2 1) P 64) (hq : Bound (dir 2 1) Q 96) (b c : K) :
    Bound (dir 2 1) (rightShift b c P Q) 96 ∧
    retreat 1 2 96 (rightShift b c P Q) =
      backRight b c (retreat 1 2 64 P) (retreat 1 2 96 Q) := by
  have hx : Bound (dir 2 1) (x K^8) 32 := ((bound_x K _).pow 8).mono (by decide)
  refine ⟨(hq.sub ((hx.mul hp).C_mul b)).sub ((((bound_x K _).pow 24).C_mul c).mono
    (by decide)),?_⟩
  have he := hx.reindex_mul hp 1
  rw [index_x (n := 16) (by decide),show (32:ℤ)+64 = ↑(96:ℕ) by decide] at he
  change reindex (dir (2:ℕ) (1:ℕ)) (↑(96:ℕ)) 1 (x K^8*P) = x K^16*retreat 1 2 64 P at he
  rw [rightShift,backRight,retreat,map_sub,map_sub,reindex_C_mul,reindex_C_mul,
    index_x (n := 48) (by decide),he]
  rfl

theorem reverse_cap (hp : Bound (dir 2 1) P 64) (hq : Bound (dir 2 1) Q 96)
    (h : x K^32 ∣ rightShift b c P Q ^ 2 - leftShift a P ^ 3) :
    Bound (dir 1 1) (delta a b c (retreat 1 2 64 P) (retreat 1 2 96 Q)) 128 := by
  obtain ⟨hp',he⟩ := reverse_left hp a
  obtain ⟨hq',hg⟩ := reverse_right hp hq b c
  have hd : Bound (dir 2 1) (rightShift b c P Q ^ 2 - leftShift a P ^ 3) 192 :=
    (hq'.pow 2).sub (hp'.pow 3)
  have heq : retreat 1 2 192 (rightShift b c P Q ^ 2 - leftShift a P ^ 3) =
      delta a b c (retreat 1 2 64 P) (retreat 1 2 96 Q) := by
    rw [delta,← he,← hg,retreat,map_sub]
    exact congrArg₂ (· - ·) (hq'.reindex_pow 1 2) (hp'.reindex_pow 1 3)
  rw [← heq]
  intro m hm
  obtain ⟨d,hv,rfl⟩ := reindex_hit hm
  have := x_order_le h hv
  have ha := hd d hv
  rw [wt_dir,idx_left,idx_right,wt_dir]
  rw [wt_dir] at ha
  omega

end J2.SevenOrbit
