module

public import J2.FourteenB.Table

/-! # Reading the quartic tables at any lower precision -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {z a b c d u v l t : R}
    {i j k m n D : ℕ} {T : Sheet}

open Check.Filtered

def model (t b l u v c : R) :=
  ((1+X)^4+C u*X^2*(1+X)^2+C v*X^3*(1+X)+C c*X^4)*
    (1+C b*X+C (b^2+l)*X^2)*(1+C t*X^5)

structure PointData (i j k m : ℕ) (t b l u v c : R) (q : Point R) : Prop where
  tEq : Form.run q tau = C t
  bEq : Form.run q root = C b
  lEq : Form.run q (errorTerm i) = C l
  uEq : Form.run q (second j) = C u
  vEq : Form.run q (third k) = C v
  cEq : Form.run q (fourth m) = C c

theorem PointData.input_run {q : Point R} (h : PointData i j k m t b l u v c q) :
    Form.run q (input i j k m) = model t b l u v c := by
  simp only [input,Form.run_add,Form.run_mul,Form.run_num,Form.run_mono,Form.run_power,
    h.tEq,h.bEq,h.lEq,h.uEq,h.vEq,h.cEq,model,map_add,map_pow,Nat.cast_one,pow_one]

structure View (T : Sheet) (i j k m n : ℕ) (w : R[X]) (t b l u v c : R) where
  q : Point R
  nil : q.z^n = 0
  data : PointData i j k m t b l u v c q
  rows : Sheet.Fits q w T

variable [CharP R 5]

theorem View.equal (h : View T i j k m n w t b l u v c) {p r : Form}
    (he : Form.check 5 n 0 (Form.num 1*(p-r)) = true) :
    Form.run h.q p = Form.run h.q r := by
  have hh := Form.eq_zero (e:=h.q) (by decide) (by decide) h.nil he
  rw [Form.run_mul,Form.run_num,Nat.cast_one,one_mul,Form.run_sub,sub_eq_zero] at hh
  exact hh

theorem build (hz : z^n = 0) (hn : n ≤ D) (hs : Stem f g w)
    (hf : f = model t b l u v c) (hb : z^200 ∣ b)
    (hl : z^i ∣ l) (hu : z^j ∣ u) (hv : z^k ∣ v) (hc : z^m ∣ c)
    (he : Sheet.valid 5 D 19 8 (input i j k m) T = true) :
    Nonempty (View T i j k m n w t b l u v c) := by
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨L,rfl⟩ := hl
  obtain ⟨U,rfl⟩ := hu
  obtain ⟨V,rfl⟩ := hv
  obtain ⟨A,rfl⟩ := hc
  let q : Point R := ⟨z,fun j => if j = 2 then t else if j = 3 then B else
    if j = 5 then L else if j = 7 then U else if j = 11 then V else A⟩
  have hq : PointData i j k m t (z^200*B) (z^i*L) (z^j*U) (z^k*V) (z^m*A) q := by
    constructor
    · simp [tau,q,Check.Filtered.factor,Check.value_prime _ (by decide : Nat.Prime 2)]
    · simp [root,q,Check.Filtered.factor,Check.value_prime _ (by decide : Nat.Prime 3)]
    · simp [errorTerm,q,Check.Filtered.factor,Check.value_prime _ (by decide : Nat.Prime 5)]
    · simp [second,q,Check.Filtered.factor,Check.value_prime _ (by decide : Nat.Prime 7)]
    · simp [third,q,Check.Filtered.factor,Check.value_prime _ (by decide : Nat.Prime 11)]
    · simp [fourth,q,Check.Filtered.factor,Check.value_prime _ (by decide : Nat.Prime 13)]
  have hd : q.z^D = 0 := by
    change z^D = 0
    rw [← Nat.add_sub_of_le hn,pow_add,hz,zero_mul]
  exact ⟨⟨q,hz,hq,Sheet.fits5 hd (hq.input_run.trans hf.symm) hs he⟩⟩

end J2.FourteenB
