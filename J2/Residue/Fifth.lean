module

public import J2.Residue.Half
public import J2.Residue.Regular

/-! # Recovering the first-moment bound at reverse aspect ratio three -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q G R H : Plane K} {m p r s b u v w : ℕ}
    {a c d : K} {L : Polynomial K}

/-- Clear the three possible negative powers in the original linear weight.
The constant term a prescribes the positive end, c and d fit the reverse end. -/
def cubicWeight (a c d : K) : Plane K :=
  x K^3*(y K-C c)-C d*x K-C a

theorem cubic_height (a c d : K) : Bound (axis 1) (cubicWeight a c d) 1 :=
  ((((bound_x _ _).pow 3).mul ((bound_y _ _).sub ((bound_C _ _).mono (by decide)))).mono
    (by decide)).sub (((bound_x _ _).C_mul _).mono (by decide)) |>.sub ((bound_C _ _).mono (by decide))

theorem cubic_center (a c d : K) :
    center c (cubicWeight a c d) = x K^3*y K-C d*x K-C a := by
  simp [cubicWeight,center]

theorem cubic_reverse (a c d : K) :
    Bound (dir 1 (-2)) (center c (cubicWeight a c d)) 1 ∧
    border (reindex (dir 1 (-2)) 1 1 (center c (cubicWeight a c d))) =
      Polynomial.X-Polynomial.C d := by
  rw [cubic_center]
  constructor
  · exact (((((bound_x _ _).pow 3).mul (bound_y _ _)).mono
      (by decide)).sub ((bound_x _ _).C_mul _)).sub ((bound_C _ _).mono (by decide))
  rw [map_sub,map_sub,map_sub,show x K^3*y K = monomial (idx 3 1) 1 by simp [monomial_pair],
    reindex_term,reindex_C_mul,show x K = monomial (idx 1 0) 1 by simp [monomial_pair],
    reindex_term,reindex_C]
  norm_num [wt_idx]

theorem choose_shift (h : Bound (axis 1) P m) (hm : 0 < m) :
    ∃ d : K, ∀ z : K, (border P).rootMultiplicity z ≤ m ∧
      ((border P).rootMultiplicity z = m → z = d) := by
  have hd : (border P).natDegree ≤ m := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [← slice_border,h.slice_zero (by omega),Polynomial.eval_zero]
  by_cases he : ∃ d : K, (border P).rootMultiplicity d = m
  · obtain ⟨d,h₁⟩ := he
    have hn : border P ≠ 0 := by rintro hz; simp [hz] at h₁; omega
    refine ⟨d,fun z => ⟨(order_le_degree _ _).trans hd,fun h₂ => ?_⟩⟩
    by_contra hne
    have := Cover.two_orders hn hne
    omega
  exact ⟨0,fun z => ⟨(order_le_degree _ _).trans hd,fun h₂ => (he ⟨z,h₂⟩).elim⟩⟩

theorem square_bound (h : Opposite.Edge P Q H r s (3*b) b u v w c)
    (hy : Bound (axis 1) Q (↑(s*b:ℕ))) (hl : 2*u ≤ v) :
    Bound (dir 1 (-2)) (center c Q) (↑(s*b:ℕ)) := by
  intro i hi
  have h₁ := h.second.bound i hi
  have h₂ := shift_bound hy c i hi
  rw [Opposite.reverseDir,wt_dir,Nat.cast_mul,h.weight] at h₁
  rw [wt_axis,Nat.cast_mul] at h₂
  rw [wt_dir,Nat.cast_mul]
  push_cast at h₁
  apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr h.pp)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ v-2*u by omega)
  linear_combination h₁+h₃

variable [CharZero K] [IsAlgClosed K]

/-- After multiplication by X³ the required strict inequality at order
five is a degree deficit of three. The only possible equality pole at
the preceding order is removed by the free quadratic coefficient. -/
theorem fifth_bound (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : slice P m ≠ 0) (hd : (slice P m).natDegree = 3*m)
    (hw : Bound (dir 1 (-2)) (center c P) m) (hj : Keller P Q)
    (a : K) (hpow : 0 < p) :
    ∃ d : K, ∀ {L : Polynomial K} {R : Plane K},
      Fraction P (cubicWeight a c d*Q^p) m L R → L ≠ 0 → slice R (m-1) ≠ 0 →
      (slice R (m-1)).natDegree+3 ≤ (L*slice P m).natDegree := by
  obtain ⟨d,hδ⟩ := choose_shift (reindex_y (w := dir 1 (-2)) m (shift_bound hp c)) hm
  refine ⟨d,?_⟩
  intro L R h hL hR
  obtain ⟨hg,hg'⟩ := cubic_reverse a c d
  have h' : Fraction (center c P) (center c (cubicWeight a c d)*(center c Q)^p) m L
      (center c R) := by
    simpa [moveY,center] using h.move (-(Polynomial.C c))
  have h₁ : (slice (center c P) m).coeff (3*m) ≠ 0 := by
    rw [shift_slice hp,← hd,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr ht
  have h₂ : (slice (center c R) (m-1)).coeff (slice R (m-1)).natDegree ≠ 0 := by
    rw [slice_coeff,shift_entry h.low hm,← slice_coeff,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hR
  obtain ⟨V,B,W,i,N,F,hv,hs,hi,hn,hb⟩ := h'.weighted_direction (shift_bound hp c) hm hw
    (by decide) (by omega) h₁ (along_degree le_rfl _) h₂
    ((Opposite.shift_keller c).comp hj) (by omega) hg hpow
  rw [Polynomial.natDegree_mul hL ht,hd]
  by_contra! hle
  have hx := (hs.power p).denominator (by decide : 0 < 1)
  rw [pow_one,one_mul] at hx
  apply hn
  refine hv.kill_factor hm hi hx (by decide) (by omega) ?_
  intro z
  rw [Int.toNat_natCast]
  refine ⟨(hδ z).1,fun hz => ?_⟩
  rw [hg',Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,(hδ z).2 hz,sub_self]

theorem fifth (h : Horizontal P Q H r s (3*b) b)
    (hs : ∀ t : K, t ≠ 0 → 2*(row H).rootMultiplicity t < b)
    (hw : Bound (dir 1 (-2)) (center c Q) (↑(s*b:ℕ))) (a : K) (hpow : 0 < p) :
    ∃ (d : K) (L : Polynomial K) (R : Plane K), Fraction Q (cubicWeight a c d*P^p) (s*b) L R ∧
      L ≠ 0 ∧ (∃ k : ℕ, L*slice Q (s*b) ∣ slice R (s*b-1)*Polynomial.X^k) ∧
      (slice R (s*b-1) ≠ 0 →
        (slice R (s*b-1)).natDegree+3 ≤ (L*slice Q (s*b)).natDegree) := by
  obtain ⟨ht,hd,_⟩ := h.right_orders
  have hy := (h.minimal.horizontal_right h.right).bound
  have hm := Nat.mul_pos h.data.right_pos h.pos
  rw [mul_left_comm] at hd
  obtain ⟨d,hd'⟩ := fifth_bound hy hm ht hd hw h.minimal.keller.swap a hpow
  have hg := cubic_height a c d
  obtain ⟨n,R,hr⟩ := fraction hy hm (hg.mul ((h.minimal.horizontal h.left).bound.pow p))
  have hn := pow_ne_zero n ht
  exact ⟨d,_,R,hr,hn,h.only_weight hs hr hn hg hpow,hd' hr hn⟩

end J2.Residue
