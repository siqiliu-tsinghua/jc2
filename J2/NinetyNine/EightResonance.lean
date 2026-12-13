module

public import J2.NinetyNine.EightBracket

/-! # Resonances after clearing the leading polynomial -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight

variable {K : Type*} [Field K] {P S V : Plane K} {α : Family K} {f : Polynomial K}
  {n k : ℕ} {u E F : ℤ}

open Polynomial in
def ode (α : Family K) (u : ℤ) (f : Polynomial K) : Polynomial K :=
  (u:Polynomial K)*M α*f-3*D α*derivative f

open Polynomial in
theorem relation (h : ode α u f = 0) : RowRel 3 u (s α) f := by
  apply mul_left_cancel₀ (show D α ≠ 0 from mul_ne_zero X_ne_zero α.ne)
  unfold ode at h
  rw [Int.cast_ofNat]
  linear_combination -s α*h - (u:Polynomial K)*f*s_log α

open Polynomial in
theorem s_zero (α : Family K) : (s α).rootMultiplicity 0 = 1 := by
  apply simple_order
  · simp [s]
  · simp [s,derivative_mul,α.nz]

variable [CharZero K]

open Polynomial in
theorem order (h : ode α u f = 0) (hn : f ≠ 0) :
    3*(f.rootMultiplicity 0:ℤ) = u := by
  have hpos := (show 0 < (s α).rootMultiplicity 0 by rw [s_zero α]; decide).trans_le
    (order_le_degree _ _)
  simpa [s_zero α] using (relation h).orders (by decide) (sn α) hn hpos 0

theorem no_resonance (h : ode α u f = 0) (hu : ¬ 3 ∣ u) : f = 0 := by
  by_contra hn
  exact hu ⟨_,(order h hn).symm⟩

theorem resonance (h : ode α u f = 0) (hn : f ≠ 0) :
    ∃ (k : ℕ) (c : K), u = 3*k ∧ f = Polynomial.C c*s α^k := by
  let k := f.rootMultiplicity 0
  have he : u = 3*k := (order h hn).symm
  have hh : RowRel 3 u (s α) (s α^k) := by
    rw [he,mul_comm]
    exact (show RowRel 3 3 (s α) (s α) from rfl).pow k
  obtain ⟨c,_,hc⟩ := (relation h).unique hh (by decide) (sn α) hn (pow_ne_zero _ (sn _))
  exact ⟨k,c,he,hc⟩

open MvPolynomial

theorem top_ode (hp : MonicY P 6) (hv : Bound (axis 1) V n)
    (hj : Bound (axis 1) (br α 2 3 P V) 4) : ode α (9-n) (slice V n) = 0 := by
  have he := hj.slice_zero (j := 6+n-1) (by omega)
  rw [br_eq,slice_sub,slice_along_mul,slice_along_mul,
    hp.euler_at hv _ _ (by omega),hp.euler_at hv _ _ (by omega)] at he
  apply mul_left_cancel₀ (show (-2:Polynomial K) ≠ 0 by norm_num)
  simp only [ode,eulerOp,M,N,D] at he ⊢
  push_cast at he ⊢
  linear_combination he

omit [CharZero K] in
theorem br_pad (α : Family K) (E F : ℤ) (P V : Plane K) (c : K) (k : ℕ) :
    br α E (F+k) P (C c*(along (s α)^k*V)) =
      C c*(along (s α)^k*br α E F P V) := by
  simp only [br,twist,pderiv_C,pderiv_mul,Int.cast_add,Int.cast_natCast]
  rw [show pderiv 1 (along (s α)^k) = 0 by rw [pderiv_pow,along_dy,mul_zero]]
  linear_combination pderiv 1 P*C c*V*log_pow α k

omit [CharZero K] in
theorem pad_top (h : MonicY P n) (α : Family K) (c : K) (k : ℕ) :
    Bound (axis 1) (C c*(along (s α)^k*P)) n ∧
    slice (C c*(along (s α)^k*P)) n = Polynomial.C c*s α^k := by
  rw [← map_pow]
  exact ⟨((along_bound _).mul h.bound).C_mul _ |>.mono (by omega),by
    rw [slice_scale,slice_along_mul,h.top,mul_one]⟩

theorem peel (hp : MonicY P 6) (hs : MonicY S 3)
    (hv : Top (axis 1) V n) (hn : n < 9) (hj : Bound (axis 1) (br α 2 3 P V) 4) :
    ∃ W : Plane K, ∃ c : K, Bound (axis 1) (V-W) ((n:ℤ)-1) ∧
      br α 2 3 P W = C c*(along (s α)^2*br α 2 1 P S) := by
  have he := top_ode hp hv.bound hj
  have hv' : slice V n ≠ 0 := row_ne (homogeneous_face _ _ _) hv.ne
  obtain ⟨k,c,hk,he'⟩ := resonance he hv'
  have hd {U : Plane K} (h : MonicY U n) :
      Bound (axis 1) (V-C c*(along (s α)^k*U)) ((n:ℤ)-1) := by
    obtain ⟨hb,hq⟩ := pad_top h α c k
    apply (hv.bound.sub hb).drop_slice
    rw [slice_sub,hq,he',sub_self]
  rcases (show n = 0 ∧ k = 3 ∨ n = 3 ∧ k = 2 ∨ n = 6 ∧ k = 1 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hu : MonicY (1:Plane K) 0 :=
      ⟨by simpa using bound_y_pow K 0,by simpa using slice_y_pow (K := K) 0 0⟩
    refine ⟨_,0,hd hu,?_⟩
    rw [show (3:ℤ) = 0+↑(3:ℕ) by decide,br_pad,show br α 2 0 P 1 = 0 by simp [br,twist],
      mul_zero,mul_zero,map_zero,zero_mul]
  · exact ⟨_,c,hd hs,br_pad _ _ 1 _ _ _ _⟩
  · refine ⟨_,0,hd hp,?_⟩
    rw [show (3:ℤ) = 2+↑(1:ℕ) by decide,br_pad,show br α 2 2 P P = 0 by unfold br; ring,
      mul_zero,mul_zero,map_zero,zero_mul]

theorem trim (hp : MonicY P 6) (hs : MonicY S 3)
    (hps : Bound (axis 1) (br α 2 1 P S) 4)
    (hv : Bound (axis 1) V u) (hb : u < 9)
    (hj : Bound (axis 1) (br α 2 3 P V) 4) :
    ∃ c : K, br α 2 3 P V = C c*(along (s α)^2*br α 2 1 P S) := by
  induction hn : (u+1).toNat using Nat.strong_induction_on generalizing u V with
  | h n ih =>
    by_cases hz : V = 0
    · exact ⟨0,by simp [hz,br,twist]⟩
    obtain ⟨B,hB⟩ := top_exists (axis 1) hz
    have hle := hB.le hv
    obtain ⟨v,_,hu⟩ := hB.realized
    rw [wt_axis] at hu
    subst B
    obtain ⟨W,c,hw,he⟩ := peel hp hs hB (by omega) hj
    have hw' : Bound (axis 1) (br α 2 3 P W) 4 := by
      rw [he,← map_pow]
      exact (((along_bound _).mul hps).C_mul _).mono (by decide)
    have hh := hj.sub hw'
    rw [← br_sub] at hh
    obtain ⟨e,hv'⟩ := ih _ (by omega) hw (by omega) hh rfl
    refine ⟨e+c,?_⟩
    rw [br_sub,he] at hv'
    rw [map_add,add_mul,← hv',sub_add_cancel]

end J2.NinetyNine.Eight
