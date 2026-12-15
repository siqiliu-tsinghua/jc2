module

public import J2.GD.Unit
public import J2.UnitSource.Terminal
public import J2.UnitSource.Split
public import J2.Local.Tree

/-! # Local charts with a nonconstant unit in the bracket -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V H : Plane K} {r s D c k a b d e l : ℕ}

/-- The source is a monomial in x times a unit at the chosen point. -/
structure UnitChart (P Q : Plane K) (r s D c k : ℕ) : Prop where
  left : 1 < r
  right : r < s
  coprime : Nat.Coprime r s
  dp : 0 < D
  heavy : D < c*k
  bound : c ≤ (r+s)*D
  first : Starts P (r*k)
  second : Starts Q (s*k)
  source : UnitSource (↑(r*D:ℕ)) (↑(s*D:ℕ)) ((r+s)*D-c) P Q

namespace UnitChart

theorem rp (h : UnitChart P Q r s D c k) : 0 < r := Nat.zero_lt_of_lt h.left
theorem sp (h : UnitChart P Q r s D c k) : 0 < s := h.rp.trans h.right
theorem kp (h : UnitChart P Q r s D c k) : 0 < k :=
  Nat.pos_of_ne_zero fun he => by have := h.heavy; simp [he] at this

theorem move (h : UnitChart P Q r s D c k) (ha : 0 < a) (z : K) :
    UnitChart (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) r s D c k :=
  ⟨h.left,h.right,h.coprime,h.dp,h.heavy,h.bound,h.first.shift (by simp [shiftY,ha.ne']),
    h.second.shift (by simp [shiftY,ha.ne']),h.source.shift ha z⟩

theorem layer (h : UnitChart P Q r s D c k) (ha : 0 < a) (hb : 0 < b) :
    ∃ J : K, Layer a b (↑(r*D:ℕ) + ↑(s*D:ℕ))
      (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q) (b*(c:ℤ)) (C J) := by
  obtain ⟨W,he,hn⟩ := h.source
  have hs := GD.unit_layer ha hb hn he
  rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add,sub_sub_cancel] at hs
  exact ⟨_,hs⟩

theorem top (h : UnitChart P Q r s D c k) (ha : 0 < a) (hb : 0 < b) :
    Top (inward a b) (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q)
      (↑((r+s)*D-c:ℕ)*inward a b 0) := by
  obtain ⟨J,hj⟩ := h.layer ha hb
  rw [inward_zero,Nat.cast_sub h.bound,add_mul,Nat.cast_add,
    show (↑(r*D:ℕ)+↑(s*D:ℕ)-(c:ℤ))*(-b) = b*(c:ℤ)-b*(↑(r*D:ℕ)+↑(s*D:ℕ)) by ring]
  exact hj.top

theorem tie (h : UnitChart P Q r s D c k) : ∃ a b, Tie P Q r s k a b := by
  have hr := Nat.mul_pos h.rp h.kp
  have hs := Nat.mul_pos h.sp h.kp
  let n := (r+s)*D-c
  have hx : ¬Reached P Q (r*k) (s*k) (n+1) 1 := by
    rintro ⟨hp,hq⟩
    have hh := (h.top (Nat.succ_pos n) (by decide : 0 < 1)).le (hp.localJac hq _ _)
    rw [inward_zero,inward_one,Nat.cast_one] at hh
    have h₁ := Nat.le_mul_of_pos_right (n+1) hr
    have h₂ := Nat.le_mul_of_pos_right (n+1) hs
    change (↑n:ℤ)* -1 ≤ _ at hh
    omega
  obtain ⟨i,j,t,_⟩ := tie_before h.first h.second hr hs (Nat.succ_pos n) (by decide) hx
  exact ⟨i,j,t.ap,t.bp,t.coprime,by simpa only [mul_one] using t.first,
    by simpa only [mul_one] using t.second,by simpa only [mul_one] using t.wide⟩

theorem cut (h : UnitChart P Q r s D c k) (t : Tie P Q r s k a b) :
    ∃ d e, Cut r s D c k a b d e := by
  have h₀ := (h.top t.ap t.bp).le (t.first.localJac t.second _ _)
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

variable [CharZero K]

theorem critical (h : UnitChart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (he : e = (r+s)*d) :
    b ∣ r ∨ b ∣ s := by
  have hn := Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp
  have hdiv : b ∣ (r+s)*k-1 := u.coprime.symm.dvd_of_dvd_mul_left
    ⟨_,(u.critical_eq he h.bound hn).symm⟩
  have hco : Nat.Coprime b k :=
    Nat.Coprime.of_dvd_left hdiv (Nat.Coprime.of_dvd_right (dvd_mul_left k (r+s))
      ((Nat.coprime_self_sub_left (by omega : 1 ≤ (r+s)*k)).mpr (Nat.coprime_one_left _)))
  by_contra! hno
  have he' := u.critical_eq he h.bound hn
  rw [Nat.mul_sub a,add_mul r s k,mul_one] at he'
  have hsum : a*(r*k)+a*(s*k) = a+b*((r+s)*D-c) := by
    have := Nat.mul_le_mul_left a (show 1 ≤ (r+s)*k from hn)
    rw [mul_one,add_mul] at this
    rw [← mul_add]; omega
  exact h.source.terminal t.ap t.bp hsum
    (mt (fun hh => hco.dvd_of_dvd_mul_right (t.coprime.symm.dvd_of_dvd_mul_left hh)) hno.1)
    (mt (fun hh => hco.dvd_of_dvd_mul_right (t.coprime.symm.dvd_of_dvd_mul_left hh)) hno.2)
    ⟨t.first,t.second⟩

end UnitChart

end J2
