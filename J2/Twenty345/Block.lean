module

public import J2.Twenty345.Basis

/-! # The second block of leading coefficients is again a moment matrix -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue Hankel
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {z v : K} {G W : Plane K} {i j : ℕ} {α a : K → K}
variable {n : ℕ}
open Matrix

def hank (l : ℕ → K) (n : ℕ) := Matrix.of (fun r t : Fin n => l (r.val+t.val))

def row (s : Finset K) (n : ℕ) (d : ℕ) : Index s n → ℕ :=
  Sum.elim (fun _ => 3) (fun _ => d)

omit [Field K] [CharZero K] [IsAlgClosed K] in
theorem row_total (s : Finset K) (n d : ℕ) :
    ∑ r, row s n d r = s.card*3+n*d := by
  simp [row,Fintype.sum_sum_type]

omit [CharZero K] [IsAlgClosed K] in
theorem unit_at {B : K[X]} (hb : B.eval 0 ≠ 0) (hh : At i (B*A) v) :
    At i A (A.coeff i) ∧ B.eval 0*A.coeff i = v := by
  have hc : IsCoprime (X : K[X]) B := by
    rw [irreducible_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_eq_eval_zero]
    exact hb
  have hd : X^i ∣ A := hc.pow_left.dvd_of_dvd_mul_left (by
    obtain ⟨D,hD,_⟩ := hh
    exact ⟨D,hD⟩)
  have he := at_coeff (X_pow_dvd_iff.mp hd)
  refine ⟨he,?_⟩
  obtain ⟨D,hD,hD'⟩ := he
  have hx : At i (B*A) (B.eval 0*A.coeff i) :=
    ⟨B*D,by rw [hD,mul_left_comm],by rw [eval_mul,hD']⟩
  exact hx.coeff.symm.trans hh.coeff

namespace Input
variable (h : Input P Q R f J) (b : Spots P Q f J α a)
include h b

theorem core {s : Finset K} (hs : s = group f 3)
    {D : Matrix (Index s n) (Index s n) K[X]}
    (hr : ∀ r t, Read P (basis s n α r * basis s n α t * Q) P 40 128 (D r t)) :
    At (30+n*9) D.det
      ((Matrix.diagonal (top s (first f a))).det * (hank (moment s (curved f a)) n).det) := by
  subst s
  let s := group f 3
  let B := Matrix.of fun (r : Fin n) (t : ↥s) => (D (.inr r) (.inl t)).coeff 8
  let M := fromBlocks (Matrix.diagonal (top s (first f a))) 0 B (hank (moment s (curved f a)) n)
  have hm (r t : Index s n) : At (row s n 5 r + row s n 4 t) (D r t) (M r t) := by
    have hg := hr r t
    cases r <;> cases t <;> simp only [basis,Sum.elim_inl,Sum.elim_inr] at hg
    · rename_i r t
      have hh := h.read hg (i := 6) (by decide)
        (fun z => (border (lines α (s.erase r.val)*lines α (s.erase t.val))).eval z *
          first f a z) (fun z hz _ hv => (b z hz).base hv)
      rw [map_mul,lines_border,lines_border,top_sum] at hh
      change At 6 _ (Matrix.diagonal (top s (first f a)) r t)
      rw [← hh]
      exact at_coeff (fun k hk => h.line_zero b (j := 0) (W := _)
        (by rw [pow_zero,one_mul]) (by decide) hg (by omega))
    · rename_i r t
      have hx : At 8 (D (.inl r) (.inr t)) _ := at_coeff (fun k hk =>
        h.line_zero b (j := 1) (W := lines α (s.erase r.val)*y K^t.val)
          (by rw [pow_one,mul_left_comm]) (by decide) hg (by omega))
      exact hx.smaller (by decide : 7 < 8)
    · rename_i r t
      exact at_coeff (i := 8) (fun k hk =>
        h.line_zero b (j := 1) (W := y K^r.val*lines α (s.erase t.val))
          (by rw [pow_one,mul_assoc]) (by decide) hg (by omega))
    rename_i r t
    have he : lines α s*y K^r.val*(lines α s*y K^t.val) = lines α s^2*y K^(r.val+t.val) := by
      rw [pow_two,pow_add]; ring
    change At 9 _ (moment s (curved f a) (r.val+t.val))
    rw [← h.next_row b he hg]
    exact at_coeff (fun k hk => h.line_zero b he (by decide) hg (by omega))
  have he := At.det hm
  rw [row_total,row_total,show s.card = 5 from h.profile.1,
    show 5*3+n*5+(5*3+n*4) = 30+n*9 by omega] at he
  unfold M at he
  rwa [det_fromBlocks_zero₁₂] at he

end Input

end J2.Twenty345
