module

public import J2.Sixfold392.Quad

/-! # Cancellation of the two cubic coefficients -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

structure Band (P : Plane K) (e : ℕ) (d a b c : K) : Prop extends Wedge P e d a b c d where
  high : Bound (dir 1 2) P (↑(2*(2*e):ℕ))

theorem Band.sub (p : Band P e d a b c) (q : Band Q e d a b c) : Band (P-Q) e d a b c :=
  ⟨p.toWedge.sub q.toWedge,p.high.sub q.high⟩

theorem Band.scale (p : Band P e d a b c) (z : K) :
    Band (MvPolynomial.C z*P) e d a b c := ⟨p.toWedge.scale z,p.high.C_mul _⟩

theorem band_quad : Band (quad a b c d t) 1 d a b c := ⟨quad_wedge,quad_high⟩

theorem Band.pow (p : Band P 1 d a b c) (e : ℕ) : Band (P^e) e d a b c :=
  ⟨p.toWedge.pow e,(p.high.pow e).mono (by simp;omega)⟩

theorem rise (P Q : Plane K) (hi : 0 < i) (n : ℕ) :
    ∃ R : Plane K, (P+x K^i*Q)^(n+1)-P^(n+1) = x K^i*R ∧
      border R = ↑(n+1:ℕ)*(border P)^n*border Q := by
  induction n with
  | zero => exact ⟨Q,by ring,by simp⟩
  | succ n ih =>
    obtain ⟨R,he,hb⟩ := ih
    refine ⟨R*(P+x K^i*Q)+P^(n+1)*Q,?_,?_⟩
    · linear_combination (P+x K^i*Q)*he
    · simp [hb,hi.ne']
      ring

theorem balance [CharZero K] (ha : a ≠ 0) (h : Wedge P 6 d a b c w)
    (hh : Bound (dir 1 2) P 24) (hb : border P = (X*(X-C a))^6) : w = d := by
  let H := quad a b c d 0
  let M := MvPolynomial.C (d-w)*y K
  have hs : x K^4 ∣ P-(H+x K^3*M)^6 := by
    apply (h.sub (through.pow 6)).start ha
    · exact (loose hh).sub ((test_high.pow 6).mono (by decide))
    · simp [hb]
  obtain ⟨T,hT⟩ := hs
  obtain ⟨R,he,hR⟩ := rise H M (by decide : 0 < 3) 5
  have hI : P-H^6 = x K^3*(R+x K*T) := by linear_combination hT+he
  have hu : Bound (dir 1 2) (x K^3*(R+x K*T)) 24 :=
    hI ▸ (hh.sub ((quad_high.pow 6).mono (by decide)))
  by_contra hn
  have hz : border (R+x K*T) = 6*(X*(X-C a))^5*(C (d-w)*X) := by
    simp [hR,H,M]
  have hd : (border (R+x K*T)).natDegree = 11 := by
    rw [hz,natDegree_mul (mul_ne_zero (by norm_num) (by simp [X_sub_C_ne_zero]))
      (mul_ne_zero (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hn))) X_ne_zero),
      natDegree_mul (by norm_num) (by simp [X_sub_C_ne_zero]),natDegree_pow,
      natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X_sub_C,
      natDegree_C_mul (sub_ne_zero.mpr (Ne.symm hn)),natDegree_X]
    norm_num
  have hl := lip (k := 2) (e := 6) hu (ne_zero_of_natDegree_gt (show 0 < (border (R+x K*T)).natDegree by omega))
  omega


theorem Band.variation (h : Band P e d a b c) (he : 4 ≤ e) (ha : a ≠ 0)
    (hz : border P = 0) : ∃ T : Plane K, ∃ z : K,
      P = x K^4*T ∧ border T = C z*(X*(X-C a))^(e-1) :=
  h.next he ha h.high (h.start ha (loose h.high) hz)

theorem Band.trim [CharZero K] (h : Band P 6 d a b c) (ha : a ≠ 0)
    (hb : border P = (X*(X-C a))^6) :
    ∃ t : K, x K^5 ∣ P-quad a b c d t^6 := by
  let H := quad a b c d 0
  have hH : Band (H^6) 6 d a b c := band_quad.pow _
  obtain ⟨T,z,hT,hz⟩ := (h.sub hH).variation (by decide) ha (by simp [hb,H])
  let t := z/6
  obtain ⟨R,he,hR⟩ := rise H (MvPolynomial.C t) (by decide : 0 < 4) 5
  have hr : border (T-R) = 0 := by
    rw [map_sub,hz,hR,show z = 6*t by unfold t; ring]
    rw [map_mul,map_ofNat]
    norm_num [H]
    ring
  obtain ⟨S,hS⟩ := x_dvd hr
  refine ⟨t,S,?_⟩
  rw [show quad a b c d t = H + x K^4*MvPolynomial.C t by simp [H,quad,mul_comm]]
  linear_combination hT - he + x K^4*hS

end J2.Sixfold392
