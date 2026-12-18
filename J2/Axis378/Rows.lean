module

public import J2.Axis378.Descent

/-! # Three successive horizontal rows of the vector field equation -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable {p q : Mask} {D : Plane K}

/-- Allow a common list of positions for several adjacent coefficients. -/
theorem Fits.enlarge (hp : Fits P p) (hq : Fits Q q) (i j : ℕ)
    (l : List (ℕ × ℕ)) (hl : l.Nodup) (hbox : l.all (fun d => decide (d.1 ≤ i ∧ d.2 ≤ j)) = true)
    (he : pairs p q i j ⊆ l) :
    entry (P*Q) i j = (l.map fun d => entry P d.1 d.2 * entry Q (i-d.1) (j-d.2)).sum := by
  have hm : (pairs p q i j).Nodup :=
    List.Nodup.filter _ (List.nodup_range.product List.nodup_range)
  rw [hp.product hq i j _ rfl,← List.sum_toFinset _ hm,← List.sum_toFinset _ hl]
  apply Finset.sum_subset
  · intro d hd
    exact List.mem_toFinset.mpr (he (List.mem_toFinset.mp hd))
  rintro ⟨k,m⟩ hk hn
  by_contra hh
  apply hn
  have hh₁ : k ≤ i ∧ m ≤ j := of_decide_eq_true (List.all_eq_true.mp hbox _ (List.mem_toFinset.mp hk))
  simp [pairs,hp _ _ (left_ne_zero_of_mul hh),hq _ _ (right_ne_zero_of_mul hh)]
  omega

structure Rows (F U V D : Plane K) : Prop where
  shape : Shape F 2 10 16
  gap : entry F 0 9 = 0
  source : Fits D shiftD
  u : Fits U stripU
  v : Fits V stripV
  flow : Flow F U V D

def defect (U V D : Plane K) (i : ℕ) := 3*entry U i 1 + 7*entry V i 2 - 16*entry D i 1

theorem Rows.ten (h : Rows F U V D) (hl : 10 ≤ i) (hr : i ≤ 13) :
    2*entry U i 0 + 10*entry V i 1 = 16*entry D i 0 := by
  have ht := congrArg (fun P => entry P (i+2) 10) h.flow.act
  rw [entry_add,entry_scale,
    h.shape.fits.θ'.product h.u _ _ [(2,10)] (by interval_cases i <;> decide +kernel),
    h.shape.fits.dy'.product h.v _ _ [(2,9)] (by interval_cases i <;> decide +kernel),
    h.shape.fits.product h.source _ _ [(2,10)] (by interval_cases i <;> decide +kernel)] at ht
  norm_num [entry_θ,entry_dy] at ht
  apply mul_left_cancel₀ h.shape.high
  linear_combination ht

theorem Rows.nine (h : Rows F U V D) (hl : 10 ≤ i) (hr : i ≤ 13) :
    10*entry F 2 10*entry V i 0 + entry F 2 9*(2*entry U i 0+9*entry V i 1-16*entry D i 0)
      + entry F 1 9*(entry U (i+1) 0+9*entry V (i+1) 1-16*entry D (i+1) 0) = 0 := by
  have ht := congrArg (fun P => entry P (i+2) 9) h.flow.act
  rw [entry_add,entry_scale,
    h.shape.fits.θ'.enlarge h.u (i+2) 9 [(0,9),(1,9),(2,9)] (by decide)
      (by interval_cases i <;> decide) (by interval_cases i <;> decide +kernel),
    h.shape.fits.dy'.enlarge h.v (i+2) 9 [(0,8),(1,8),(2,8),(2,9)] (by decide)
      (by interval_cases i <;> decide) (by interval_cases i <;> decide +kernel),
    h.shape.fits.enlarge h.source (i+2) 9 [(0,9),(1,9),(2,9)] (by decide)
      (by interval_cases i <;> decide) (by interval_cases i <;> decide +kernel)] at ht
  norm_num [entry_θ,entry_dy,h.gap] at ht
  linear_combination ht

theorem Rows.eight (h : Rows F U V D) (hl : 10 ≤ i) (hr : i ≤ 13) :
    9*entry F 2 9*entry V i 0 + 9*entry F 1 9*entry V (i+1) 0 +
      entry F 2 8*(2*entry U i 0+8*entry V i 1-16*entry D i 0) +
      entry F 1 8*(entry U (i+1) 0+8*entry V (i+1) 1-16*entry D (i+1) 0) +
      entry F 0 8*(8*entry V (i+2) 1-16*entry D (i+2) 0) +
      entry F 3 7*defect U V D (i-1) = 0 := by
  have ht := congrArg (fun P => entry P (i+2) 8) h.flow.act
  rw [entry_add,entry_scale,
    h.shape.fits.θ'.enlarge h.u (i+2) 8 [(0,8),(1,8),(2,8),(3,7)] (by decide)
      (by interval_cases i <;> decide) (by interval_cases i <;> decide +kernel),
    h.shape.fits.dy'.enlarge h.v (i+2) 8 [(0,7),(0,8),(1,7),(1,8),(2,7),(2,8),(3,6)] (by decide)
      (by interval_cases i <;> decide) (by interval_cases i <;> decide +kernel),
    h.shape.fits.enlarge h.source (i+2) 8 [(0,8),(1,8),(2,8),(3,7)] (by decide)
      (by interval_cases i <;> decide) (by interval_cases i <;> decide +kernel)] at ht
  norm_num [entry_θ,entry_dy,h.gap,show i+2-3 = i-1 by omega] at ht
  unfold defect
  linear_combination ht

theorem Rows.stop (h : Rows F U V D) (hi : 13 < i) :
    entry U i 0 = 0 ∧ entry V i 1 = 0 ∧ entry D i 0 = 0 ∧ entry V i 0 = 0 := by
  have hs := h.flow.outside (i := i) (j := 0) (by omega)
  refine ⟨hs.1,hs.2,?_,?_⟩
  · by_contra he
    have : i+4*0 ≤ 13 := of_decide_eq_true (h.source _ _ he)
    omega
  by_contra he
  have hh := h.v _ _ he
  simp only [stripV,decide_eq_true_eq] at hh
  omega

theorem Rows.zero [CharZero K] (h : Rows F U V D) (hi : 9 < i) : defect U V D i = 0 := by
  have huv := h.flow.strip h.shape h.source (i := i) (j := 1)
    (by decide) (by omega) (by omega)
  have hd : entry D i 1 = 0 := by
    by_contra he
    have : i+4*1 ≤ 13 := of_decide_eq_true (h.source _ _ he)
    omega
  simp [defect,huv.1,huv.2,hd]

end J2.Axis378
