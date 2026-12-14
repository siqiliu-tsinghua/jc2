module

public import J2.TwoFiftyTwo.DoubleCover.First
public import J2.Twin.Rows
public import J2.Quintic.Shift
public import J2.Residue.Unpad

/-! # A cubic approximate square root with a short quartic remainder -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Polynomial

variable {K : Type*} [Field K] {P Q H N T : Plane K} {a b c d t D E J k : K}

structure Root (H : Plane K) : Prop where
  bound : Bound ordinary H 3
  unit : entry H 0 3 = 1
  zero : entry H 0 0 = 0
  short : entry H 1 0 = 0
  nz : entry H 0 1 ≠ 0

structure Remainder (N : Plane K) : Prop where
  bound : Bound ordinary N 4
  n₀₃ : entry N 0 3 = 0
  n₀₄ : entry N 0 4 = 0
  n₁₃ : entry N 1 3 = 0
  n₄₀ : entry N 4 0 = 0

theorem unpad {r m : ℕ} (hb : Bound ordinary (x K^r*P) (r+m:ℕ)) :
    Bound ordinary P m := by
  intro l hl
  rw [wt_ordinary,degree_pair]
  have he : entry P (l 0) (l 1) ≠ 0 := by
    rw [entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hl
  rw [← Residue.entry_pad _ _ _ r] at he
  by_contra! ht
  exact he (entry_zero hb (by omega))

def root (a b u v m n e : K) : Plane K :=
  vertical (cubic a b) + x K^1*vertical (C u*X+C v*X^2) +
    x K^2*vertical (C m+C n*X) + x K^3*vertical (C e)

theorem at_root (a b u v m n e : K) (i j : ℕ) :
    entry (root a b u v m n e) i j =
      (if i = 0 then (if j = 3 then 1 else 0)+(if j = 2 then a else 0)+
        (if j = 1 then b else 0) else 0) +
      (if i = 1 then (if j = 1 then u else 0)+(if j = 2 then v else 0) else 0) +
      (if i = 2 then (if j = 0 then m else 0)+(if j = 1 then n else 0) else 0) +
      (if i = 3 ∧ j = 0 then e else 0) := by
  rw [← coeffX_coeff]
  simp only [root,coeffX_add,coeffX_x_vertical,coeffX_vertical,coeff_add,cubic]
  by_cases h₀ : i = 0
  · subst i; simp [coeff_X_pow,coeff_X,eq_comm]
  by_cases h₁ : i = 1
  · subst i; simp [coeff_X_pow,coeff_X,eq_comm]
  by_cases h₂ : i = 2
  · subst i; simp [coeff_C,coeff_X,eq_comm]
  by_cases h₃ : i = 3
  · subst i; simp [coeff_C]
  simp [h₀,h₁,h₂,h₃]

theorem is_root (a u v m n e : K) (hb : b ≠ 0) : Root (root a b u v m n e) := by
  refine ⟨?_,by simp [at_root],by simp [at_root],by simp [at_root],by simp [at_root,hb]⟩
  intro l hl
  rw [wt_ordinary,degree_pair]
  have he : entry (root a b u v m n e) (l 0) (l 1) ≠ 0 := by
    rw [entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hl
  by_contra! hd
  apply he
  rw [at_root]
  split_ifs <;> first | omega | simp

theorem root_dvd {u v : K} (m n e : K) (hp : border P = cubic a b^2)
    (hq : coeffX P 1 = 2*cubic a b*(C u*X+C v*X^2)) :
    x K^2 ∣ P-root a b u v m n e^2 := by
  apply dvd_succ_of_coeffX (i := 1)
  · rw [pow_one]
    exact x_dvd (by simp [root,hp])
  rw [coeffX_sub,sq,coeffX_mul,hq]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.sub_zero,
    root,coeffX_add,coeffX_x_vertical,coeffX_vertical]
  norm_num
  ring

theorem UnitPair.root [CharZero K] [IsAlgClosed K] {f : K[X]} (h : UnitPair P Q c d t D E J)
    (hh : Head P Q f) (hj : Jet P Q f) :
    ∃ H N k, Root H ∧ Remainder N ∧ border H = f ∧
      P = H^2+x K^2*N+MvPolynomial.C k*x K^6 := by
  obtain ⟨u,v,hu⟩ := h.first hh hj
  obtain ⟨a,b,hb,rfl⟩ := hh.split
  let n := (entry P 2 4-v^2)/2
  let m := (entry P 2 3-2*u*v)/2-a*n
  let e := entry P 3 3/2-v*n
  let S := DoubleCover.root a b u v m n e
  have hs := is_root a u v m n e hb
  obtain ⟨R,hR⟩ := root_dvd m n e hh.left hu
  have hr : Bound ordinary R 4 := by
    apply unpad (r := 2) (m := 4)
    rw [← hR]
    exact h.left.degree.sub (hs.bound.pow 2)
  let w := entry R 4 0
  let M := R-MvPolynomial.C w*x K^4
  have hm (i j : ℕ) :
      entry M i j = entry P (i+2) j-entry (S*S) (i+2) j -
        w*(if 4 = i ∧ 0 = j then 1 else 0) := by
    rw [show M = _ from rfl,entry_sub,entry_scale,entry_x,← Residue.entry_pad R i j 2,
      ← hR,entry_sub,sq]
  refine ⟨S,M,w,hs,⟨hr.sub (((bound_x _ _).pow 4).C_mul w),?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [hm,S,entry_mul,Finset.sum_range_succ,at_root]
    unfold m
    ring
  · norm_num [hm,S,entry_mul,Finset.sum_range_succ,at_root]
    unfold n
    ring
  · norm_num [hm,S,entry_mul,Finset.sum_range_succ,at_root]
    unfold e
    ring
  · simp [M,w,entry_sub,entry_scale,entry_x]
  · simp [S,DoubleCover.root]
  · unfold M S
    linear_combination hR

end J2.TwoFiftyTwo.DoubleCover
