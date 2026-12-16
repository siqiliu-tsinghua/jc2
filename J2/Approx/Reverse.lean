module

public import J2.Approx.Rim

/-! # Recovering a missing corner from the opposite polynomial approximation -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment
variable {K : Type*} [Field K] {P : Plane K} {m M : ℕ}

theorem Box.pow (h : Box P m M) (n : ℕ) : Box (P^n) (n*m) (n*M) :=
  ⟨by rw [Nat.cast_mul]; exact h.left.pow _,by rw [Nat.cast_mul]; exact h.right.pow _⟩

theorem Box.turn_pow (h : Box P m M) (n : ℕ) :
    turn (n*m) (n*M) (P^n) = (turn m M P)^n := by
  induction n with
  | zero => simp only [zero_mul,pow_zero]; simpa using turn_y (K := K) 0 0
  | succ i ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ,(h.pow i).turn_mul h,ih]

end J2.Moment

namespace J2.Approx
open Moment Residue

variable {K : Type*} [Field K] {P S U : Plane K} {m n e l : ℕ} {d : K}

/-- The extra factor of Y turns the residue test into a constant
coefficient test. Each of the two reverse centres has weight k. -/
def balanced (k : ℕ) (d : K) : Plane K := (y K * (y K-C d*x K))^k * y K

@[simp] theorem border_balanced (k : ℕ) (d : K) :
    border (balanced k d) = Polynomial.X^(2*k+1) := by
  simp [balanced,pow_succ,pow_mul]

private theorem pair_box (d : K) : Box (y K * (y K-C d*x K)) 1 2 := by
  constructor
  · exact ((bound_y _ _).mul (((bound_y _ _).mono (by decide : axis 0 1 ≤ 1)).sub
      ((bound_x _ _).C_mul d))).mono (by decide)
  · exact ((bound_y _ _).mul ((bound_y _ _).sub
      (((bound_x _ _).C_mul d).mono (by decide : axis 1 0 ≤ axis 1 1)))).mono (by decide)

private theorem boxY : Box (y K) 1 1 :=
  ⟨(bound_y _ _).mono (by decide),bound_y _ _⟩

theorem balanced_box (k : ℕ) (d : K) : Box (balanced k d) (k+1) (2*k+1) := by
  simpa only [balanced,mul_one,mul_comm k 2] using ((pair_box d).pow k).mul boxY

theorem turn_balanced (k : ℕ) (d : K) :
    Moment.turn (k+1) (2*k+1) (balanced k d) = y K * (y K-C d*x K)^k := by
  have ht : Moment.turn 1 2 (y K * (y K-C d*x K)) = y K-C d*x K := by
    rw [show y K * (y K-C d*x K) = y K^2-monomial (idx 1 1) d by
      simp [monomial_pair]; ring,map_sub,turn_y,Moment.turn_monomial]
    simp [monomial_pair]
  have hy : Moment.turn 1 1 (y K) = y K := by simpa using turn_y (K := K) 1 1
  have hh := ((pair_box d).pow k).turn_mul boxY
  rw [(pair_box d).turn_pow,ht,hy,mul_one,mul_comm k 2,mul_comm ((y K-C d*x K)^k)] at hh
  exact hh

def factor (d : K) : Plane K := y K^2 * (y K-C d*x K)

theorem factor_eq (d : K) : factor d = balanced 1 d := by unfold factor balanced; ring

@[simp] theorem border_factor (d : K) : border (factor d) = Polynomial.X^3 := by
  rw [factor_eq,border_balanced]

theorem factor_box (d : K) : Box (factor d) 2 3 := by
  rw [factor_eq]; exact balanced_box 1 d

theorem turn_factor (d : K) :
    Moment.turn 2 3 (factor d) = y K * (y K-C d*x K) := by
  rw [factor_eq]; simpa using turn_balanced 1 d

theorem truncate (h : Level (dir 1 1) S m) (l : ℕ) :
    ∃ U, border U = border S ∧ Level (dir 1 1) U m ∧ Box U l m ∧ x K^(l+1) ∣ S-U := by
  obtain ⟨U,V,hv,hu⟩ := cut_x S (l+1)
  have hg : Level (dir 1 1) U m := by
    intro t ht
    have hi := hu t ht
    rw [wt_axis] at hi
    apply h
    have hh : entry S (t 0) (t 1) = entry U (t 0) (t 1) := by
      rw [hv,entry_add,entry_x_pow_mul (by omega : t 0 < l+1),add_zero]
    rw [entry,entry,idx_eta] at hh
    exact mem_support_iff.mpr (hh.trans_ne (mem_support_iff.mp ht))
  refine ⟨U,by simp [hv],hg,⟨by simpa using hu,?_⟩,⟨V,by rw [hv,add_sub_cancel_left]⟩⟩
  intro t ht
  have := hg t ht
  rw [wt_axis]; rw [wt_dir,dir_one] at this; omega

variable [CharZero K] [IsAlgClosed K]

theorem balanced_reverse {k : ℕ} (hk : 0 < e+k) (hn : 1 < n) (h : Rim (n*e) P d)
    (hl : Level (dir 1 1) P (2*(n*e))) (hp : MonicY P (2*(n*e))) :
    ∃ T, border T = Polynomial.X^(e+k+1) ∧ y K ∣ T ∧
      x K^(2*(e+k+1)) ∣ (y K*(y K-C d*x K)^k)^n * Moment.turn (n*e) (2*(n*e)) P - T^n := by
  let W := Moment.turn (n*e) (2*(n*e)) P
  have hb := (show Box P (n*e) (2*(n*e)) from ⟨h.width,hp.bound⟩).border_turn hp.top
  have ht : border ((y K^k)^n*tilt d W) = Polynomial.X^(n*(e+k)) := by
    rw [map_mul,map_pow,map_pow,border_y,border_tilt,show border W = _ from hb,
      ← pow_mul,← pow_add,show k*n+n*e = n*(e+k) by ring]
  have hw : Bound (inward 2 1) ((y K^k)^n*tilt d W) (-((2:ℤ)*↑(n*(e+k):ℕ))) := by
    apply ((((bound_y _ _).pow k).pow n).mul (h.reverse hl)).mono
    simp [inward]; ring_nf; exact le_rfl
  obtain ⟨T,ht',he⟩ := lift_weighted hn (by omega) (by decide) ht hw
    (by omega : 1*(2*(e+k+1)-1) < 2*(e+k+1))
  refine ⟨y K*tilt (-d) T,by rw [map_mul,border_y,border_tilt,ht',← pow_succ'],dvd_mul_right _ _,?_⟩
  have hi := map_dvd (tilt (-d)) he
  rw [map_pow,show tilt (-d) (x K) = x K by simp [tilt],map_sub,map_mul,map_pow,map_pow,tilt_add,
    neg_add_cancel,tilt_zero,map_pow,
    show tilt (-d) (y K) = y K-C d*x K by simp [tilt,shiftY,sub_eq_add_neg]] at hi
  rw [mul_pow,mul_pow, mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right hi _

/-- For a column of height twice its width, the forward lifted root
cannot reach the outermost allowed X power on the horizontal axis. -/
theorem balanced_corner {k : ℕ} (hk : 0 < e+k) (hn : 1 < n) (h : Rim (n*e) P d)
    (hl : Level (dir 1 1) P (2*(n*e))) (hp : MonicY P (2*(n*e)))
    (hs : Level (dir 1 1) S (2*e+(2*k+1))) (ht : (border S).coeff (2*e+(2*k+1)) = 1)
    (he : x K^(e+k+1+1) ∣ (balanced k d)^n*P-S^n) : entry S (e+k+1) 0 = 0 := by
  obtain ⟨U,hu,hl',hb,hd⟩ := truncate hs (e+k+1)
  have hh := x_dvd_entry hd (Nat.lt_succ_self _) 0
  rw [entry_sub,sub_eq_zero] at hh
  rw [hh,← hb.read (Nat.add_zero _) (Nat.zero_add _)]
  have hv : x K^(e+k+1+1) ∣ U^n-(balanced k d)^n*P := by
    have hz := dvd_add he (hd.trans (sub_dvd_pow_sub_pow S U n))
    rw [sub_add_sub_cancel] at hz
    exact (dvd_neg.mpr hz).trans (by rw [neg_sub])
  have hr := Moment.turn_low hv (n := (n-1)*(e+k+1)) (m := n*(e+k+1)) (by
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (e+k+1) hn.le
    rw [one_mul] at this
    omega) (by exact Nat.mul_pos (by omega) (by omega))
    (n*(2*e+(2*k+1)))
  have hv' : Box P (n*e) (2*(n*e)) := ⟨h.width,hp.bound⟩
  have hf := ((balanced_box k d).pow n).turn_mul hv'
  rw [show n*(k+1)+n*e = n*(e+k+1) by ring,show n*(2*k+1)+2*(n*e) = n*(2*e+(2*k+1)) by ring] at hf
  rw [map_sub,hb.turn_pow,hf,(balanced_box k d).turn_pow,turn_balanced] at hr
  obtain ⟨T,ht',hy,hx⟩ := balanced_reverse hk hn h hl hp
  have hb' := hb.border_turn (by rw [hl'.slice_corner,hu,ht,map_one])
  have hz := compare_low hn hb' ht' hr (l := 2*(e+k+1)) (by
    rw [show ∀ a b c : Plane K, a-b-(a-c) = c-b by intros; ring]
    exact hx)
  have heq := x_dvd_entry hz (by omega : 2*e+(2*k+1) < 2*(e+k+1)) 0
  rw [entry_sub,sub_eq_zero] at heq
  obtain ⟨V,rfl⟩ := hy
  have hy' : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
  rw [heq,← slice_coeff,slice_mul]
  simp [hy']

theorem reverse_rim_lift (hn : 1 < n) (h : Rim (n*e) P d)
    (hl : Level (dir 1 1) P (2*(n*e))) (hp : MonicY P (2*(n*e))) :
    ∃ T, border T = Polynomial.X^(e+2) ∧ y K ∣ T ∧
      x K^(2*e+4) ∣ (y K*(y K-C d*x K))^n * Moment.turn (n*e) (2*(n*e)) P - T^n := by
  simpa only [pow_one,show 2*(e+1+1) = 2*e+4 by ring]
    using balanced_reverse (k := 1) (by omega) hn h hl hp

theorem corner (hn : 1 < n) (h : Rim (n*e) P d)
    (hl : Level (dir 1 1) P (2*(n*e))) (hp : MonicY P (2*(n*e)))
    (hs : Level (dir 1 1) S (2*e+3)) (ht : (border S).coeff (2*e+3) = 1)
    (he : x K^(e+2+1) ∣ (factor d)^n*P-S^n) : entry S (e+2) 0 = 0 := by
  rw [factor_eq] at he
  exact balanced_corner (k := 1) (by omega) hn h hl hp hs ht he

end J2.Approx
