module

public import J2.Twisted.Resonance
public import J2.Double.Resonance

/-! # Remove the three possible resonances and preserve the fiber at zero -/

@[expose] public section
noncomputable section
namespace J2.Twisted
open MvPolynomial

variable {K : Type*} [Field K] {P S V : Plane K} {h : Polynomial K} {n d : ℕ} {u : ℤ}

theorem pad (h : Polynomial K) (E F : ℤ) (P V : Plane K) (c : K) (k : ℕ) :
    br h E (F+k) P (C c*(along h^k*V)) =
      C c*(along h^k*br h E F P V) := by
  simp only [br,op,pderiv_C,pderiv_mul,Int.cast_add,Int.cast_natCast]
  rw [show pderiv 1 (along h^k) = 0 by rw [pderiv_pow,along_dy,mul_zero]]
  linear_combination pderiv 1 P*C c*V*log_pow h k

theorem pad_top (hp : MonicY P n) (h : Polynomial K) (c : K) (k : ℕ) :
    Bound (axis 1) (C c*(along h^k*P)) n ∧
    slice (C c*(along h^k*P)) n = Polynomial.C c*h^k := by
  rw [← map_pow]
  exact ⟨((along_bound _).mul hp.bound).C_mul _ |>.mono (by omega),by
    rw [slice_scale,slice_along_mul,hp.top,mul_one]⟩

variable [CharZero K]

theorem peel (hd : 0 < d) (hh : Simple h) (hp : MonicY P (2*d)) (hs : MonicY S d)
    (hv : Top (axis 1) V (n:ℤ)) (hn : n < 3*d)
    (hj : Bound (axis 1) (br h 2 3 P V) (2*(d:ℤ)-2)) :
    ∃ (W : Plane K) (c : K), Bound (axis 1) (V-W) ((n:ℤ)-1) ∧
      br h 2 3 P W = C c*(along h^2*br h 2 1 P S) ∧
      (h.eval 0 = 0 → border W = 0) := by
  have hr := rel hp hv.bound (by omega) hj (by omega)
  have hv' : slice V n ≠ 0 := row_ne (homogeneous_face _ _ _) hv.ne
  obtain ⟨k,c,hk,he⟩ := hh.resonance (by omega) hr hv'
  have hw {U : Plane K} (h₁ : MonicY U n) :
      Bound (axis 1) (V-C c*(along h^k*U)) ((n:ℤ)-1) := by
    obtain ⟨hb,hq⟩ := pad_top h₁ h c k
    apply (hv.bound.sub hb).drop_slice
    rw [slice_sub,hq,he,sub_self]
  have het : 3*(1:ℤ)*(↑(2*d:ℕ):ℤ)-2*1*n = (↑(2*d:ℕ):ℤ)*k := by simpa using hk
  rcases Double.resonance hd (Nat.coprime_one_right _) hn het with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hu : MonicY (1:Plane K) 0 :=
      ⟨by simpa using bound_y_pow K 0,by simpa using slice_y_pow (K := K) 0 0⟩
    refine ⟨_,0,hw hu,?_,fun hz => by simp [border_along,hz]⟩
    rw [show (3:ℤ) = 0+↑(3*1:ℕ) by decide,pad,show br h 2 0 P 1 = 0 by simp [br,op],
      mul_zero,mul_zero,map_zero,zero_mul]
  · refine ⟨_,c,hw hs,?_,fun hz => by simp [border_along,hz]⟩
    rw [show (3:ℤ) = 1+↑(2*1:ℕ) by decide,pad,mul_one]
  · refine ⟨_,0,hw hp,?_,fun hz => by simp [border_along,hz]⟩
    rw [show (3:ℤ) = 2+↑(1:ℕ) by decide,pad,show br h 2 2 P P = 0 by unfold br; ring,
      mul_zero,mul_zero,map_zero,zero_mul]

theorem trim (hd : 0 < d) (hh : Simple h) (hp : MonicY P (2*d)) (hs : MonicY S d)
    (hps : Bound (axis 1) (br h 2 1 P S) (2*(d:ℤ)-2))
    (hv : Bound (axis 1) V u) (hb : u < 3*(d:ℤ))
    (hj : Bound (axis 1) (br h 2 3 P V) (2*(d:ℤ)-2)) :
    ∃ c : K, br h 2 3 P V = C c*(along h^2*br h 2 1 P S) ∧
      (h.eval 0 = 0 → border V = 0) := by
  induction hn : (u+1).toNat using Nat.strong_induction_on generalizing u V with
  | h n ih =>
    by_cases hz : V = 0
    · exact ⟨0,by simp [hz,br,op],by simp [hz]⟩
    obtain ⟨B,hB⟩ := top_exists (axis 1) hz
    have hle := hB.le hv
    obtain ⟨v,_,hu⟩ := hB.realized
    rw [wt_axis] at hu
    subst B
    obtain ⟨W,c,hw,he,hw₀⟩ := peel hd hh hp hs hB (by omega) hj
    have hw' : Bound (axis 1) (br h 2 3 P W) (2*(d:ℤ)-2) := by
      rw [he,← map_pow]
      exact (((along_bound _).mul hps).C_mul _).mono (by omega)
    have hr := hj.sub hw'
    rw [← sub] at hr
    obtain ⟨e,hv',hv₀⟩ := ih _ (by omega) hw (by omega) hr rfl
    refine ⟨e+c,?_,fun ht => ?_⟩
    · rw [sub,he] at hv'
      rw [map_add,add_mul,← hv',sub_add_cancel]
    · simpa [hw₀ ht] using hv₀ ht

end J2.Twisted
