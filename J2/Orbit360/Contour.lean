module

public import J2.Orbit360.AngleUnits

/-! # Reading a residue from the angular quotient -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


theorem read_sides (R H U V : Plane K)
    (hr : Low R m) (hu : Bound (dir 1 (-↑b)) (U-1) (-1))
    (hv : Bound (dir (-1) b) V 0) (ha : 0 < a) (hm : 0 < m)
    (ht : t = b*i+a*(m-1)) :
    entry (ang a b 0 R*U+x K^(a*m)*ang a b 0 H*V) t i = entry R i (m-1) := by
  have hr' : Bound (inward a b) R (-(↑(0:ℕ):ℤ)) := by simpa using nonpos R a b
  have h₁ : entry (ang a b 0 R*(U-1)) t i = 0 := by
    by_contra hn
    have hh := (ang_low hr' hr hm).mul hu _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right,mul_one,mul_neg,mul_comm (↑i:ℤ) (↑b),← Nat.cast_mul] at hh
    omega
  have h₂ : entry (x K^(a*m)*ang a b 0 H*V) t i = 0 := by
    by_contra hn
    have hh := ((((bound_x K _).pow (a*m)).mul (ang_nonpos a b H)).mul hv)
      _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right,mul_neg,mul_one,mul_comm (↑i:ℤ) (↑b),
      ← Nat.cast_mul,dir_zero] at hh
    rw [show a*m = a*(m-1)+a by rw [← Nat.mul_succ,show (m-1).succ = m by omega]] at hh
    omega
  rw [mul_sub,mul_one,entry_sub,sub_eq_zero] at h₁
  rw [entry_add,h₂,add_zero,h₁,ang_read hr' ha (j := m-1) (by omega)]

def Ratio (E G L : Plane K) (r i : ℕ) :=
  ∀ n ≤ r, ∀ k ≤ i, entry (E*L) n k = entry G n k

theorem ratio (ht : Value P Q m N i v)
    (hm : 0 < m) (ha : 0 < a)
    (hp : Bound (inward a b) P (-(↑(a*m:ℕ):ℤ)))
    (hq : Bound (inward a b) Q (-(n:ℤ)))
    (he : n+r = b*i+a*(m-1)) (hn : a*m+(n+r+i+1) ≤ b*N) :
    ∃ L, Ratio (ang a b (a*m) P) (ang a b n Q) L r i ∧ entry L r i = v := by
  obtain ⟨B,R,h,hb,hr⟩ := ht
  obtain ⟨V,H,Z,T,hv,h₁,h₂⟩ := h.at_zero hb hm
  have hb' : Bound (inward a b) B (-(↑(a*m:ℕ):ℤ)) := by
    rw [Nat.cast_mul]
    apply (h.weights hm hb (a := a) (b := b) (by omega)).mp
    rwa [← Nat.cast_mul]
  let l := n+r+i+1
  obtain ⟨D,hD,hd⟩ := pole_inv hb' h.monic ha hm l
  obtain ⟨W,hW,hw⟩ := regular_inv hv ha b l
  have hu := pole_close hp hb' h₁ (show a*m+l ≤ b*N by omega)
  have ht' : Close l (ang a b (a*m) P*(D*W)) 1 := by
    apply (hu.times (D*W)).trans
    rw [mul_mul_mul_comm]
    simpa only [one_mul] using hD.prod hW
  refine ⟨ang a b n Q*(D*W),?_,?_⟩
  · intro j hj k hk
    rw [mul_left_comm,mul_comm]
    simpa only [one_mul] using (ht'.times (ang a b n Q)).read (i := j) (j := k) (by omega)
  rw [← entry_pad _ r i n,← mul_assoc,← ang_unpad hq,add_comm r n]
  have hg := num_close hb' h₂ (show l ≤ b*N by omega)
  have hc : Close l (ang a b 0 Q*(D*W)) (ang a b 0 R*D+x K^(a*m)*ang a b 0 H*W) := by
    apply (hg.times (D*W)).trans
    have hu' := (hW.times (ang a b 0 R*D)).plus (hD.times (x K^(a*m)*ang a b 0 H*W))
    rw [one_mul,one_mul] at hu'
    convert hu' using 1
    ring
  rw [hc.read (by omega : n+r+i < l),read_sides R H D W h.low hd hw ha hm he,hr]

end J2.Orbit360
