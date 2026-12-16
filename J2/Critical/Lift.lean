module

public import J2.Critical.Track

/-! # Lifting a simple root one coefficient at a time -/

@[expose] public section
noncomputable section
namespace J2.Critical
open Polynomial IsLocalRing Good

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {R : Subalgebra ℤ K} {c a b d t : K} {i j k n m : ℕ}
    {f g h : K[X]} {F G H : (ResidueField O)[X]}
variable {P Q L A B : Plane K} {U V : Plane (ResidueField O)}

/-- The fixed linear part suffices to improve the approximation by one
    coefficient at each step. -/
def lift {S : Type*} [CommRing S] (P : Plane S) (u v : S) : ℕ → S[X]
  | 0 => C u
  | n+1 => lift P u v n - C v*track (lift P u v n) P

theorem lift_map {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (P : Plane S) (u v : S) (i : ℕ) :
    (lift P u v i).map φ = lift (MvPolynomial.map φ P) (φ u) (φ v) i := by
  induction i with
  | zero => rw [lift,lift,map_C]
  | succ i ih => rw [lift,lift,Polynomial.map_sub,Polynomial.map_mul,map_C,track_map,ih]

structure Simple (P : Plane K) (a d : K) : Prop where
  root : (border P).eval a = 0
  unit : d*(derivative (border P)).eval a = 1

namespace Simple
variable (hs : Simple P a d)
include hs

theorem center (i : ℕ) : (lift P a d i).eval 0 = a := by
  induction i with
  | zero => simp [lift]
  | succ i ih => rw [lift,eval_sub,eval_mul,track_zero,ih,hs.root,mul_zero,sub_zero]

theorem close (i : ℕ) : X^(i+1) ∣ track (lift P a d i) P := by
  induction i with
  | zero =>
    rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,track_zero,hs.center,hs.root]
  | succ i ih =>
    obtain ⟨D,he,hd⟩ := slope P (hs.center (i+1)) (hs.center i)
    have hh : X ∣ 1-C d*D := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_one,eval_mul,eval_C,hd,hs.unit,sub_self]
    have ht : track (lift P a d (i+1)) P = track (lift P a d i) P*(1-C d*D) := by
      rw [show lift P a d (i+1) = lift P a d i - C d*track (lift P a d i) P from rfl] at he ⊢
      linear_combination he
    rw [ht,pow_succ X (i+1)]
    exact mul_dvd_mul ih hh

theorem stable (A : Plane K) (hm : i ≤ m) :
    (track (lift P a d m) A).coeff i = (track (lift P a d i) A).coeff i := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih,← sub_eq_zero,← coeff_sub]
    obtain ⟨D,hd,_⟩ := slope A (hs.center (m+1)) (hs.center m)
    refine (X_pow_dvd_iff (n := m+1)).mp ?_ i (by omega)
    rw [hd,lift,sub_right_comm,sub_self,zero_sub,neg_mul,dvd_neg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hs.close _) _) _

end Simple

theorem lift_red {α δ : ResidueField O} (hp : RedPlane O P U) (ha : Red O a α)
    (hd : Red O d δ) (i : ℕ) :
    RedPoly O (lift P a d i) (lift U α δ i) := by
  obtain ⟨E,rfl,rfl⟩ := hp
  obtain ⟨u,rfl,rfl⟩ := ha
  obtain ⟨v,rfl,rfl⟩ := hd
  exact ⟨lift E u v i,lift_map ..,lift_map ..⟩

end J2.Critical
