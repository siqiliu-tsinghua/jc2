module

public import J2.UnitSource.Split

/-! # Degree divisibility from the differential equation on a genuine child -/

@[expose] public section
noncomputable section
namespace J2.UnitSource
open Polynomial Residue Cluster CommonRow

variable {K : Type*} [Field K] {P Q U V W H : Plane K} {a b k m l n r s d e D N c : ℕ}
    {z J : K} {E F R S : ℤ}

variable [CharZero K] {f : K[X]} {p q : K}

theorem clock (hr : 0 < r) (hd : 0 < d) (he : 0 < e) (hle : e ≤ (r+s)*d)
    (hf : f ≠ 0) (hdeg : 0 < f.natDegree) (hp : p ≠ 0) (hq : q ≠ 0)
    (hP : border P = C p*f^r) (hQ : border Q = C q*f^s)
    (hj : First (localJac (↑(r*d:ℕ)) (↑(s*d:ℕ)) P Q) ((r+s)*d-e) (C J)) :
    ∃ S : K[X], Clock e d f S (-1/r) := by
  have h₁ := layer_border hP (mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero _ hf)) ↑(r*d:ℕ)
  have h₂ := layer_border hQ (mul_ne_zero (C_ne_zero.mpr hq) (pow_ne_zero _ hf)) ↑(s*d:ℕ)
  have hs := hj.layer (↑(r*d:ℕ)+↑(s*d:ℕ))
  have hrel : RowRel (↑(r*d:ℕ)) (↑(r*d:ℕ)+↑(s*d:ℕ)-↑((r+s)*d-e:ℕ)-0-↑e)
      (C p*f^r) (C J) := by
    rw [Nat.cast_sub hle,add_mul,Nat.cast_add,sub_sub_cancel,sub_zero,sub_self]
    exact rowRel_C _ _ _
  have ht : 0 < (C p*f^r).natDegree := by
    rw [natDegree_C_mul hp,natDegree_pow]
    exact Nat.mul_pos hr hdeg
  obtain ⟨S,hc,_⟩ := local_eliminate h₁ h₂ hs (by decide)
    (Nat.cast_pos.mpr (Nat.mul_pos hr hd)) (Nat.cast_pos.mpr he) ht hrel
  rw [Int.toNat_natCast,Int.toNat_natCast,Int.cast_one] at hc
  exact ⟨S,hc.of_power hr hd hf hp⟩

theorem degree_dvd [IsAlgClosed K] (hr : 0 < r) (hk : 0 < k) (hc : c ≤ (r+s)*D)
    (h : UnitSource (↑(r*D:ℕ)) (↑(s*D:ℕ)) ((r+s)*D-c) P Q)
    (t : Tie P Q r s k a b) (u : Cut r s D c k a b d e) (w : Split P Q H r s k a b)
    (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) : d ∣ e*k := by
  obtain ⟨J,_,hj⟩ := h.next hc t u
  obtain ⟨hf,hd,⟨p,hp,hP⟩,⟨q,hq,hQ⟩⟩ := w.normalized t
  have hpos := hk.trans_eq hd.symm
  obtain ⟨S,hS⟩ := clock hr u.dp u.ep u.bound hf.ne_zero hpos hp hq hP hQ hj
  have hs : 1 < S.natDegree := by
    by_contra! hh
    obtain ⟨z,hz⟩ := hS.linear_root hpos hh
    rw [GD.unit_order (w.col_ne t.bp),hd] at hz
    exact hm z hz
  exact ⟨_,by rw [← hd];exact hS.degree hpos hs⟩

end J2.UnitSource
