module

public import J2.Pivot.Fiber
public import J2.Pivot.Lower
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # The polynomial product of a radial derivative over all critical points -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {R S : Type*} [CommRing R] [CommRing S]
    {P Q : Plane K} {p q : Polynomial K} {m n i : ℕ} {a b : R} {u v : L}

def bundle (P : Plane K) : Polynomial (Polynomial K) := fiber C X P

theorem bundle_map (j : K →+* R) (a : R) (P : Plane K) :
    (bundle P).map (eval₂RingHom j a) = fiber j a P := by
  have he : (eval₂RingHom j a).comp C = j := by
    ext z;exact eval₂_C ..
  rw [bundle,fiber_map,he,show eval₂RingHom j a X = a from eval₂_X ..]

def norm (P Q : Plane K) (d : ℕ) :=
  resultant (derivative (bundle P)) (bundle Q) d (bundle Q).natDegree

namespace Point
variable {h : Point K L} {J : K} {E D : ℤ}

theorem charZero [CharZero K] (h : Point K L) : CharZero L where
  cast_injective m n he := Nat.cast_injective (R := K) (h.ι.injective (by simpa using he))

def crit (h : Point K L) (u : L) (P : Plane K) := derivative (fiber h.ι u P)

def charge (h : Point K L) (u : L) (P Q : Plane K) :=
  h.weight (h.crit u P).roots (fiber h.ι u Q)

theorem top [CharZero K] (h : Point K L) (hp : MonicY P (m+1)) (u : L) :
    (h.crit u P).natDegree = m ∧ (h.crit u P).leadingCoeff = h.ι (m+1) := by
  have hu : h.ι (m+1) ≠ 0 := (_root_.map_ne_zero h.ι).mpr (by exact_mod_cast Nat.succ_ne_zero m)
  have he : (h.crit u P).coeff m = h.ι (m+1) := by
    rw [crit,coeff_derivative,fiber_coeff,hp.top,eval₂_one,one_mul,map_add,map_natCast,map_one]
  have hd : (h.crit u P).natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr
      (fiber_degree hp.bound _ _))) (he.trans_ne hu)
  exact ⟨hd,by rw [leadingCoeff,hd,he]⟩

theorem on_root (h : Point K L) (he : localJac E D P Q = MvPolynomial.C J*x K^n)
    (hz : v ∈ (h.crit u P).roots) :
    (fiber h.ι u (radial E P)).eval v * (h.crit u Q).eval v = h.ι J*u^n := by
  have hv := congrArg (eval v) (congrArg (fiber h.ι u) he)
  have he' : (derivative (fiber h.ι u P)).eval v = 0 := isRoot_of_mem_roots hz
  rw [localJac,map_sub,map_mul,map_mul,fiber_dy,fiber_dy,
    eval_sub,eval_mul,eval_mul,he',zero_mul,sub_zero,map_mul,map_pow,fiber_x,fiber_C,
    eval_mul,eval_C,eval_pow,eval_C] at hv
  exact hv

theorem charge_ne (h : Point K L) (he : localJac E D P Q = MvPolynomial.C J*x K^n)
    (hj : J ≠ 0) (hu : u ≠ 0) : h.charge u P (radial E P) ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨z,hz,he'⟩ := Multiset.mem_map.mp hz
  have h₀ := h.on_root he hz
  rw [(_root_.map_eq_zero h.ν).mp he',zero_mul] at h₀
  exact mul_ne_zero ((_root_.map_ne_zero h.ι).mpr hj) (pow_ne_zero n hu) h₀.symm

variable [CharZero K] [IsAlgClosed L]

theorem norm_value (h : Point K L) (hp : MonicY P (m+1)) (Q : Plane K) (u : L) :
    h.ν ((norm P Q m).eval₂ h.ι u) = h.charge u P Q := by
  obtain ⟨hd,hc⟩ := h.top hp u
  have hq : (fiber h.ι u Q).natDegree ≤ (bundle Q).natDegree := by
    rw [← bundle_map]; exact natDegree_map_le
  change h.ν (eval₂RingHom h.ι u (norm P Q m)) = _
  rw [norm,← resultant_map_map,← derivative_map,bundle_map,bundle_map,← hd]
  change h.ν (resultant (h.crit u P) _ (h.crit u P).natDegree _) = _
  rw [resultant_eq_prod_eval _ _ _ hq (IsAlgClosed.splits _)]
  rw [map_mul,map_pow,hc,h.constant (by exact_mod_cast Nat.succ_ne_zero m),one_pow,one_mul,
    map_multiset_prod,Multiset.map_map]
  rfl

end Point

end J2.Pivot
