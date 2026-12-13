module

public import J2.NinetyNine.EightReverse
public import J2.Coefficients.Scale

/-!
# Clearing the leading polynomial without Laurent series

Let H(0) ≠ 0. Scale the second variable by r = X³H² and the
two components by s² and s³, where s = XH⁵. Each resulting coefficient
is polynomial. For degree eight of the second component one additional
factor H is needed, supplied by the Jacobian at degree thirteen.
-/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight
open Polynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {α : Family K} {J : K} {e j : ℕ}

def r (α : Family K) := X^3*α.poly^2
def s (α : Family K) := X*α.poly^5

theorem rn (α : Family K) : r α ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
  (pow_ne_zero _ α.ne)

theorem sn (α : Family K) : s α ≠ 0 := mul_ne_zero X_ne_zero
  (pow_ne_zero _ α.ne)

theorem Block.zero (h : Block U e α) (hj : 3*e < j) : slice U j = 0 :=
  h.high.slice_zero (by omega)

set_option maxHeartbeats 550000 in
open MvPolynomial in
theorem next_row (hp : Block U 2 α) (hq : Block V 3 α)
    (hj : jac U V = -(MvPolynomial.C J*y K)) :
    let H := Polynomial.X^8*α.poly
    8 * derivative (H^2) * slice V 8 - 6 * H^2 * derivative (slice V 8) +
    9 * derivative (slice U 5) * H^3 - 5 * slice U 5 * derivative (H^3) = 0 := by
  have he := congrArg (fun P => slice P 13) hj
  rw [jac,slice_sub,slice_mul,slice_mul,← neg_mul,← map_neg,slice_scale,
    show slice (y K) 13 = 0 by simpa using slice_y_pow (K := K) 1 13] at he
  have hs : slice U 6 = _ := hp.top
  have ht : slice V 9 = _ := hq.top
  norm_num [Finset.sum_range_succ,slice_dx,slice_dy] at he
  simp (disch := decide) only [hp.zero,hq.zero,hs,ht,map_zero,mul_zero,zero_mul,zero_add,add_zero] at he
  dsimp
  linear_combination he

theorem dvd_orders [IsAlgClosed K] {p q : Polynomial K} (hp : p ≠ 0)
    (h : ∀ z : K, p.rootMultiplicity z ≤ q.rootMultiplicity z) : p ∣ q := by
  classical
  apply (IsAlgClosed.splits p).dvd_of_roots_le_roots hp
  rw [Multiset.le_iff_count]
  intro z
  rw [count_roots,count_roots]
  exact h z

theorem Family.nonzero {z : K} (α : Family K) (h : α.poly.eval z = 0) : z ≠ 0 :=
  fun he => α.nz (he ▸ h)

theorem Family.Simple.order {z : K} {α : Family K} (hs : α.Simple) (h : α.poly.eval z = 0) :
    α.poly.rootMultiplicity z = 1 := simple_order h (hs z h)

theorem next_dvd [CharZero K] [IsAlgClosed K] (hp : Block U 2 α) (hq : Block V 3 α)
    (hj : jac U V = -(MvPolynomial.C J*y K)) :
    α.poly ∣ slice V 8 := by
  let H := X^8*α.poly
  have hn : H ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) α.ne
  have he := next_row hp hq hj
  change 8 * derivative (H^2) * _ - 6 * H^2 * _ + 9 * _ * H^3 -
    5 * _ * derivative (H^3) = 0 at he
  let R := 2*slice V 8-3*H*slice U 5
  have hr : RowRel 3 8 H R := by
    norm_num [RowRel,R,derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ hn
    linear_combination -he
  have hd : H ∣ R := by
    by_cases hz : R = 0
    · rw [hz]; exact dvd_zero _
    have hh : 0 < H.natDegree := by
      rw [show H = _ from rfl,natDegree_mul (pow_ne_zero 8 X_ne_zero) α.ne,natDegree_X_pow]
      omega
    apply dvd_orders hn
    intro z
    have := hr.orders (by decide) hn hz hh z
    omega
  have hd' : H ∣ 2*slice V 8 := by
    rw [show 2*slice V 8 = R+3*H*slice U 5 by unfold R; ring]
    exact dvd_add hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hx : C (2:K)⁻¹*2 = 1 := by
    rw [← map_ofNat (C : K →+* Polynomial K) 2,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  replace hd' := dvd_mul_of_dvd_right hd' (C (2:K)⁻¹)
  rw [← mul_assoc,hx,one_mul] at hd'
  exact (dvd_mul_left α.poly (X^8)).trans hd'

theorem coprime (α : Family K) : IsCoprime X α.poly := by
  simpa using Residue.coprime_linear α.nz

theorem Block.leading (h : Block U e α) :
    s α^e*slice U (3*e) = r α^(3*e) := by
  rw [h.top,← mul_pow,pow_mul]
  congr 1
  unfold s r
  ring

theorem Block.divisible (h : Block U e α)
    (hex : ∀ j < 3*e, α.poly^(2*j-5*e) ∣ slice U j) (hj : j ≤ 3*e) :
    r α^j ∣ s α^e*slice U j := by
  rcases hj.eq_or_lt with rfl|hj
  · rw [h.leading]
  rw [r,mul_pow,← pow_mul,← pow_mul,s,mul_pow,← pow_mul]
  apply (coprime α).pow.mul_dvd
  · have hd : X^(3*j-e) ∣ slice U j :=
      X_pow_dvd_iff.mpr fun i hi => by
        by_contra hn
        have := h.low i j hn
        omega
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (show 3*j ≤ e+(3*j-e) by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul_left _ hd)) _
  · rw [mul_comm (X^e),mul_right_comm]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (show 2*j ≤ 5*e+(2*j-5*e) by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul_left _ (hex _ hj))) _

structure Scaled (U P : Plane K) (e : ℕ) (α : Family K) : Prop where
  monic : MonicY P (3*e)
  level : Level (dir 1 α.step) P (3*e)
  eqn : scaleY (r α) P = along (s α)^e*U

theorem Block.scale (h : Block U e α)
    (hex : ∀ j < 3*e, α.poly^(2*j-5*e) ∣ slice U j) :
    ∃ P, Scaled U P e α := by
  have hh : Bound (axis 1) (along (s α^e)*U) (↑(3*e:ℕ)) := by
    simpa using (along_bound (s α^e)).mul h.high
  obtain ⟨P,he⟩ := scaleY_dvd (rn α) hh (fun j hj => by
    rw [slice_along_mul]; exact h.divisible hex hj)
  have hc (j : ℕ) : r α^j*slice P j = s α^e*slice U j := by
    rw [← slice_scaleY,he,slice_along_mul]
  have hp : Bound (axis 1) P (↑(3*e:ℕ)) := by
    apply horizontal_bound
    intro j hj
    exact (mul_eq_zero.mp ((hc j).trans (by rw [h.zero (by omega),mul_zero]))).resolve_left
      (pow_ne_zero _ (rn _))
  refine ⟨P,⟨hp,mul_left_cancel₀ (pow_ne_zero (3*e) (rn α)) ?_⟩,?_,by rw [← map_pow,he]⟩
  · rw [hc,h.leading,mul_one]
  · intro d hd
    have hne : (slice P (d 1)).coeff (d 0) ≠ 0 := by
      rw [slice_coeff,entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hd
    have hn : slice P (d 1) ≠ 0 := fun hz => hne (by rw [hz,coeff_zero])
    have ht := congrArg natDegree (hc (d 1))
    rw [natDegree_mul (pow_ne_zero _ (rn _)) hn,natDegree_pow] at ht
    have hr : (r α).natDegree = 3+2*α.poly.natDegree := by
      rw [r,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ α.ne),
        natDegree_X_pow,natDegree_pow]
    have hs : (s α).natDegree = 1+5*α.poly.natDegree := by
      rw [s,natDegree_mul X_ne_zero (pow_ne_zero _ α.ne),
        natDegree_X,natDegree_pow]
    have hu := ht.le.trans natDegree_mul_le
    rw [natDegree_pow,hr,hs] at hu
    have hy := hp d hd
    rw [wt_axis] at hy
    have hs' := h.degree (d 1) (by omega)
    rw [mul_comm e (1+_),mul_comm (d 1) (3+_)] at hu
    have hh := le_natDegree_of_ne_zero hne
    rw [wt_dir,dir_one,mul_one,← Nat.cast_mul,← Nat.cast_mul]
    have hh' : d 0+d 1*α.step ≤ 3*e*α.step := by omega
    exact_mod_cast hh'

theorem scaled_pair [CharZero K] [IsAlgClosed K] (hp : Block U 2 α) (hq : Block V 3 α)
    (hj : jac U V = -(MvPolynomial.C J*y K)) :
    ∃ P Q, Scaled U P 2 α ∧ Scaled V Q 3 α := by
  obtain ⟨P,hP⟩ := hp.scale (fun j hj => by
    rw [show 2*j-5*2 = 0 by omega,pow_zero]; exact one_dvd _)
  obtain ⟨Q,hQ⟩ := hq.scale (fun j h => by
    by_cases he : j = 8
    · subst j
      rw [show 2*8-5*3 = 1 from rfl,pow_one]
      exact next_dvd hp hq hj
    · rw [show 2*j-5*3 = 0 by omega,pow_zero]; exact one_dvd _)
  exact ⟨P,Q,hP,hQ⟩

end J2.NinetyNine.Eight
