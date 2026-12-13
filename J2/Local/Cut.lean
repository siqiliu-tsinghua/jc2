module

public import J2.Local.Tie

/-! # The critical slope and the two transformed weights -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

/-- d = bD - ak and e = bc - a. The terminal case is e = (r+s)d. -/
structure Cut (r s D c k a b d e : ℕ) : Prop where
  ap : 0 < a
  bp : 0 < b
  coprime : Nat.Coprime a b
  dp : 0 < d
  ep : 0 < e
  weight : d+a*k = b*D
  source : e+a = b*c
  bound : e ≤ (r+s)*d

variable {K : Type*} [Field K] {P Q : Plane K} {r s D c k a b d e : ℕ}

theorem Chart.cut (h : Chart P Q r s D c k) (t : Tie P Q r s k a b) :
    ∃ d e, Cut r s D c k a b d e := by
  have h₀ := (h.source_top (inward a b)).le (t.first.localJac t.second _ _)
  rw [inward_zero,inward_one,Nat.cast_sub h.bound] at h₀
  push_cast at h₀
  let N : ℤ := (r:ℤ)+s
  have hb : 0 < (b:ℤ) := by exact_mod_cast t.bp
  have hp : 0 < N := by
    have := h.left
    dsimp [N]; omega
  have hle : (b:ℤ)*c-a ≤ N*((b:ℤ)*D-a*k) := by
    dsimp [N]
    linear_combination h₀
  have he : 0 < (b:ℤ)*c-a := by
    have hh : (D:ℤ) < c*(k:ℤ) := by exact_mod_cast h.heavy
    have hx := mul_lt_mul_of_pos_left hh hb
    have hy := mul_lt_mul_of_pos_left hx hp
    have hk : 1 < N*k := by
      have hlt := h.left
      have hh' := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k by have := h.kp; omega) hp.le
      dsimp [N] at hh' ⊢
      omega
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr hk.le)
    linear_combination hle + hy
  have hd := pos_of_mul_pos_right (he.trans_le hle) hp.le
  refine ⟨((b:ℤ)*D-a*k).toNat,((b:ℤ)*c-a).toNat,t.ap,t.bp,t.coprime,by omega,
    by omega,by omega,by omega,?_⟩
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul,Int.toNat_of_nonneg hd.le,Int.toNat_of_nonneg he.le,Nat.cast_add]
  exact hle

theorem Cut.weight_int (h : Cut r s D c k a b d e) :
    (d:ℤ) = b*(D:ℤ) - a*k := by
  have := h.weight
  omega

theorem Cut.source_int (h : Cut r s D c k a b d e) :
    (e:ℤ) = b*(c:ℤ) - a := by
  have := h.source
  omega

theorem Cut.excess (h : Cut r s D c k a b d e) (hg : D < c*k) : d < e*k := by
  have hl := Nat.mul_lt_mul_of_pos_left hg h.bp
  rw [← mul_assoc,← h.source,add_mul,← h.weight] at hl
  omega

theorem Cut.external (h : Cut r s D c k a b d e) (n : ℕ) :
    (b:ℤ) * ↑(n*D : ℕ) + -((a:ℤ) * ↑(n*k : ℕ)) = ↑(n*d : ℕ) := by
  push_cast
  rw [h.weight_int]
  ring

theorem Cut.diff (h : Cut r s D c k a b d e) (hc : c ≤ (r+s)*D) :
    (↑((r+s)*D-c : ℕ)) * inward a b 0 =
      -((a:ℤ)*↑(r*k : ℕ)) + -((a:ℤ)*↑(s*k : ℕ)) - inward a b 1 -
      ((↑((r+s)*d : ℕ) : ℤ) - e) := by
  rw [inward_zero,inward_one,Nat.cast_sub hc]
  push_cast
  rw [h.weight_int,h.source_int]
  ring

theorem Chart.front_zero (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d) :
    localJac (↑(r*D : ℕ)) (↑(s*D : ℕ)) (front P (r*k) a b) (front Q (s*k) a b) = 0 := by
  unfold front
  rw [← t.first.face_localJac t.second]
  apply (h.source_top _).bound.face_zero
  rw [u.diff h.bound]
  omega

theorem Chart.front_critical (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (he : e = (r+s)*d) :
    ∃ J : K, J ≠ 0 ∧ localJac (↑(r*D : ℕ)) (↑(s*D : ℕ)) (front P (r*k) a b)
      (front Q (s*k) a b) = C J * x K^((r+s)*D-c) := by
  obtain ⟨J,hJ,hj⟩ := h.equation
  refine ⟨J,hJ,?_⟩
  have hd := u.diff h.bound
  rw [he,sub_self,sub_zero] at hd
  unfold front
  rw [← t.first.face_localJac t.second,← hd,hj]
  have hh := ((isWeightedHomogeneous_X K (inward a b) 0).pow ((r+s)*D-c)).C_mul J
  rw [nsmul_eq_mul] at hh
  exact hh.weightedHomogeneousComponent_same

end J2
