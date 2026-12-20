module

public import J2.Poles.GroupMoments
public import J2.Poles.Angle
public import J2.Poles.Cancel
public import J2.Residue.CarryPowers

/-! # The first possible residue of a quotient at a direct terminal slope -/

@[expose] public section
noncomputable section
namespace J2.Poles.Direct
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q R U V G : Plane K} {f g A B W : K[X]} {z v J u y₀ : K}
    {r s D c k γ H a b d m n N i j t l : ℕ}

structure Grid (r s D c k a b d m n N i : ℕ) : Prop where
  heavy : D < c*k
  stop : Sieve.children r s D c k (Sieve.survives r s k) = false
  prime : a.Coprime b
  slope : b*((r+s)*D-c) = a*((r+s)*k-1)
  depth : b*D = a*k+d
  dp : 0 < d
  mp : 0 < m
  index : b*i+a*(m*(r*k)-1) = a*(n*(s*k))
  size : a*(m*(r*k))+(a*(n*(s*k))+1) ≤ b*N

def Point (r s k b d m n : ℕ) (u J v : K) : Prop :=
  ∃ A B W : K[X], EndForm r s k b A B u ((b:K)*J/d) ∧
    W.degree < ↑(m*(r*k):ℕ) ∧ W.coeff (m*(r*k)-1) = v*(A^m).coeff (m*(r*k)) ∧
    A^m ∣ B^n-W

abbrev Read (P Q G : Plane K) (z : K) (m n r k N i : ℕ) (v : K) :=
  Value (center z (P^m)) (center z (G*Q^n)) (m*(r*k)) N i v

namespace Grid
variable (e : Grid r s D c k a b d m n N i) (h : Face r s D c H P Q f J)
    (hz : f.rootMultiplicity z = k)
include e h hz

theorem early [CharZero K] [IsAlgClosed K] (hj : j < i)
    (hv : Read P Q G z m n r k N j v) : v = 0 := by
  have ht := h.chart hz e.heavy
  obtain ⟨U,V,path,_,t⟩ := ht.forced e.stop e.prime e.slope
  obtain ⟨α,T,hu⟩ := path.carry_powers
  have hm : Carry (center z (P^m)) (center z (Q^n)) (U^m) (V^n) α T := by
    rw [map_pow,map_pow]; exact hu _ _
  apply hm.early hv (Nat.mul_pos e.mp (Nat.mul_pos ht.rp ht.kp)) t.ap t.bp
    (t.first.inward_power m) (t.second.inward_power n) (d:=0) (by simp)
  · rw [add_zero,← e.index]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hj t.bp) _
  · have := e.size; omega

theorem point [CharZero K] [IsAlgClosed K]
    (hv : Read P Q 1 z m n r k N i v) :
    Point r s k b d m n (amplitude f k z) J v := by
  have ht := h.chart hz e.heavy
  obtain ⟨U,V,path,h',t⟩ := ht.forced e.stop e.prime e.slope
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  rw [amplitude_factor hg]
  have he := t.endForm h' path h.first h.second (h.centered z) hg e.depth e.dp
    (by rw [e.slope,← add_mul]; rw [← Nat.mul_succ,show ((r+s)*k-1).succ = (r+s)*k by
      have := Nat.mul_pos (Nat.add_pos_left ht.rp s) ht.kp; omega])
  obtain ⟨α,T,hu⟩ := path.carry_powers
  have hm : Carry (center z (P^m)) (center z (Q^n)) (U^m) (V^n) α T := by
    rw [map_pow,map_pow]; exact hu _ _
  have hd : (initialCol (U^m) a b (m*(r*k))).natDegree = m*(r*k) := by
    rw [t.first.initial_power,natDegree_pow,he.da]
  obtain ⟨W,hw,hw',hdv⟩ := hm.leading hv (Nat.mul_pos e.mp (Nat.mul_pos ht.rp ht.kp))
    t.ap t.bp (t.first.inward_power m) (t.second.inward_power n) (d:=0) (W:=1)
    (by simp) (by rw [add_zero,e.index]) (by simpa using e.size) hd
  rw [t.first.initial_power] at hw'
  rw [map_one,one_mul,t.first.initial_power,t.second.initial_power] at hdv
  exact ⟨_,_,W,he,hw,hw',hdv⟩

theorem weight [CharZero K] [IsAlgClosed K]
    (hv : Read P Q 1 z m n r k N i v) (hw : Read P Q G z m n r k N i y₀) :
    y₀ = (border G).eval z * v := by
  have ht := h.chart hz e.heavy
  obtain ⟨U,V,path,h',t⟩ := ht.forced e.stop e.prime e.slope
  obtain ⟨α,T,hu⟩ := path.carry_powers
  have hm : Carry (center z (P^m)) (center z (Q^n)) (U^m) (V^n) α T := by
    rw [map_pow,map_pow]; exact hu _ _
  have hd : (initialCol (U^m) a b (m*(r*k))).natDegree = m*(r*k) := by
    rw [t.first.initial_power,natDegree_pow]
    exact congrArg (m * ·) (h'.first.column_degree t.ap t.bp t.first)
  have hp := Nat.mul_pos e.mp (Nat.mul_pos ht.rp ht.kp)
  obtain ⟨L,hL,hL',hL''⟩ := hm.leading hv hp t.ap t.bp
    (t.first.inward_power m) (t.second.inward_power n) (d:=0) (W:=1)
    (by simp) (by rw [add_zero,e.index]) (by simpa using e.size) hd
  obtain ⟨W,hW,hW',hW''⟩ := hm.leading hw hp t.ap t.bp
    (t.first.inward_power m) (t.second.inward_power n) (d:=0)
    (by rw [pow_zero,one_mul]) (by rw [add_zero,e.index]) (by simpa using e.size) hd
  rw [map_one,one_mul] at hL''
  rw [Twin.border_test t.ap t.bp] at hW''
  exact (Amplitude.of_lead hd hp hW hW' hW'').unique
    ((Amplitude.of_lead hd hp hL hL' hL'').scale _)

end Grid

end J2.Poles.Direct
