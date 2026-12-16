module

public import J2.TripleClock.Chart
public import J2.GD.Reflection
public import J2.Good.Specialize

/-! # Triangular coefficient equations of the reversed cubic clock -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother GD

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
def radialClock (F L R : K[X]) :=
  13*(GD.radial F*(L*R)) - F*(GD.radial L*R) - 3*(F*(L*GD.radial R))

theorem reversal (hf : F.natDegree ≤ 3) (hl : L.natDegree ≤ 3) (hr : R.natDegree ≤ 12)
    (he : clockOp F L R = C d) :
    radialClock (reflect 3 F) (reflect 3 L) (reflect 12 R) = -(C d*X^17) := by
  have hh : radialClock F L R = C d*X^1 := by
    unfold radialClock GD.radial
    unfold clockOp at he
    linear_combination X*he
  have hx := congrArg (reflect (3+(3+12))) hh
  have h₁ := (radial_le F).trans hf
  have h₂ := (radial_le L).trans hl
  have h₃ := (radial_le R).trans hr
  have hd {p q : K[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 12) :
      (p*q).natDegree ≤ 3+12 := natDegree_mul_le.trans (Nat.add_le_add hp hq)
  rw [radialClock,reflect_sub,reflect_sub,
    ← map_ofNat (C : K →+* K[X]) 13,← map_ofNat (C : K →+* K[X]) 3,
    reflect_C_mul,reflect_C_mul,reflect_mul _ _ h₁ (hd hl hr),
    reflect_mul _ _ hf (hd h₂ hr),reflect_mul _ _ hf (hd hl h₃),
    reflect_mul _ _ hl hr,reflect_mul _ _ h₂ hr,reflect_mul _ _ hl h₃,
    reflect_radial hf,reflect_radial hl,reflect_radial hr,
    reflect_C_mul,reflect_monomial,revAt_le (by decide)] at hx
  norm_num [map_ofNat] at hx
  unfold radialClock
  linear_combination -hx

def width (i : ℕ) := min 4 (i+1)

theorem pair_sum (hf : F.natDegree ≤ 3) (L : K[X]) (i : ℕ) :
    (F*L).coeff i = ∑ j ∈ Finset.range (width i), F.coeff j*L.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => F.coeff j * L.coeff k)]
  symm
  apply Finset.sum_subset (Finset.range_mono (min_le_right ..))
  intro j hj hj'
  simp only [Finset.mem_range] at hj hj'
  rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),zero_mul]

def weight (i j k : ℕ) : ℤ := 3*(i:ℤ)-16*j-2*k

def row (f g r : ℕ → K) (i : ℕ) :=
  ∑ j ∈ Finset.range (width i), ∑ k ∈ Finset.range (width (i-j)),
    (weight i j k : K)*f j*g k*r (i-j-k)

theorem coefficient (hf : F.natDegree ≤ 3) (hl : L.natDegree ≤ 3) (R : K[X]) (i : ℕ) :
    (radialClock F L R).coeff i = -row F.coeff L.coeff R.coeff i := by
  simp only [radialClock,coeff_sub,coeff_ofNat_mul,pair_sum hf,pair_sum hl,
    pair_sum ((radial_le _).trans hf),pair_sum ((radial_le _).trans hl),
    radial_coeff,row,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range,width] at hj hk
  rw [Nat.cast_sub (by omega : k ≤ i-j),Nat.cast_sub (by omega : j ≤ i),weight]
  push_cast
  ring

variable {f g r s : ℕ → K}

theorem diagonal (hf : f 0 = 1) (hg : g 0 = 1)
    (he : ∀ j < i, r j = s j) :
    row f g r i - row f g s i = (↑(3*i:ℕ):K)*(r i-s i) := by
  unfold row
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 0
    (by simp [width] : 0 ∈ Finset.range (width i))]
  · rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 0
      (by simp [width] : 0 ∈ Finset.range (width (i-0)))]
    · simp [hf,hg,weight,mul_sub]
    intro k hk hk'
    simp only [Finset.mem_range,width] at hk
    rw [he (i-0-k) (by omega),sub_self]
  intro j hj hj'
  simp only [Finset.mem_range,width] at hj
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro k hk
  rw [he (i-j-k) (by omega)]

theorem unique [CharP K 61] (hf : f 0 = 1) (hg : g 0 = 1) (hz : r 0 = s 0)
    (he : ∀ j, 0 < j → j ≤ 12 → row f g r j = row f g s j)
    (hi : i ≤ 12) : r i = s i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i.eq_zero_or_pos with h|h
    · exact h ▸ hz
    have ht := diagonal hf hg (i := i) (r := r) (s := s)
      (fun j hj => ih j hj (by omega))
    rw [he i h hi,sub_self,eq_comm] at ht
    have hn : (↑(3*i:ℕ):K) ≠ 0 := Good.natCast_nonzero (by omega) (by omega : 3*i < 61)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)

theorem row_congr (hf : ∀ j < 4, f j = r j) (hg : ∀ j < 4, g j = s j)
    (u v : ℕ → K) (h : ∀ j ≤ i, u j = v j) :
    row f g u i = row r s v i := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range,width] at hj hk
  rw [hf j (by omega),hg k (by omega),h _ (by omega)]

structure Solution (f g r : ℕ → K) : Prop where
  start : r 0 = 1
  over : ∀ j, 12 < j → r j = 0
  eqns : ∀ j, 0 < j → j ≤ 16 → row f g r j = 0

theorem solve (hf : F.natDegree ≤ 3) (hl : L.natDegree ≤ 3) (hr : R.Monic)
    (dr : R.natDegree = 12) (he : clockOp F L R = C d)
    (h₁ : ∀ j < 4, f j = (reflect 3 F).coeff j)
    (h₂ : ∀ j < 4, g j = (reflect 3 L).coeff j) :
    Solution f g (reflect 12 R).coeff := by
  refine ⟨?_,?_,?_⟩
  · rw [coeff_reflect,revAt_le (by decide),Nat.sub_zero,← dr,hr.coeff_natDegree]
  · intro j hj
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_reflect_le.trans (max_le le_rfl dr.le)).trans_lt hj)
  intro j _ hj
  have hx := congrArg (fun p : K[X] => p.coeff j) (reversal hf hl dr.le he)
  rw [coefficient (natDegree_reflect_le.trans (max_le le_rfl hf))
    (natDegree_reflect_le.trans (max_le le_rfl hl)),coeff_neg,coeff_C_mul_X_pow,
    ite_eq_right (by omega),neg_zero,neg_eq_zero] at hx
  rw [row_congr h₁ h₂ _ _ (fun _ _ => rfl)]
  exact hx

def coeffs (a b c : K) : ℕ → K
  | 0 => 1
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => 0

def baseSeq (v w : K) := coeffs (-v-w) (v*w) 0

def lightSeq (v w p q c A : K) :=
  coeffs (-v-w+A*(p+q-c)) (v*w+A*(-p*w-q*v+c*(v+w))) (-A*c*v*w)

theorem seq_base (v w : K) (j : ℕ) (hj : j < 4) :
    baseSeq v w j = (reflect 3 (cubic v w)).coeff j := by
  have hh : cubic v w = X^3+C (-v-w)*X^2+C (v*w)*X := by
    unfold cubic
    simp only [map_sub,map_mul,map_neg]
    ring
  rw [hh,coeff_reflect,revAt_le (by omega)]
  interval_cases j <;>
    simp only [baseSeq,coeffs,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X] <;> norm_num

theorem seq_light (v w p q c A : K) (j : ℕ) (hj : j < 4) :
    lightSeq v w p q c A j =
      (reflect 3 (cubic v w+C A*correction v w p q c)).coeff j := by
  rw [reflect_add,coeff_add,← seq_base v w j hj,coeff_reflect,revAt_le (by omega)]
  interval_cases j <;>
    simp only [lightSeq,baseSeq,coeffs,correction,coeff_sub,coeff_add,coeff_X_pow,
      coeff_C_mul,coeff_X,coeff_C] <;> norm_num
  ring

theorem Chart.solution {t A : K} (h : Chart t e A R) :
    Solution (baseSeq (leftRoot t e) (rightRoot t e))
      (lightSeq (leftRoot t e) (rightRoot t e) ((11*(t^2-e))^5)
        ((t^2+e)^5) (2*e*t*(leftRoot t e-rightRoot t e)^2) A) (reflect 12 R).coeff := by
  obtain ⟨d,hd⟩ := h.clock
  exact solve (cubic_degree _ _).le h.ld.le h.rm h.rd hd (seq_base _ _) (seq_light _ _ _ _ _ _)

/-- A proposed solution through order twelve, four normalized residuals and
a combination of these residuals equal to a power of the excluded divisor. -/
theorem Solution.obstruction [CharP K 61] {A Z : K} (h : Solution f g r)
    (hf : f 0 = 1) (hg : g 0 = 1) (ha : A ≠ 0) (hz : Z ≠ 0)
    (s q m : ℕ → K) (hs : s 0 = 1) (ht : ∀ j, 12 < j → s j = 0)
    (he : ∀ i, 0 < i → i ≤ 16 → row f g s i +
      (if 12 < i then (↑(3*i:ℕ):K)*A^5*q (i-13) else 0) = 0)
    (hc : Z^14 + ∑ j ∈ Finset.range 4, m j*q j = 0) : False := by
  have hr : r = s := by
    funext i
    rcases le_or_gt i 12 with hi|hi
    · apply unique hf hg (h.start.trans hs.symm) _ hi
      intro j hj hj'
      rw [h.eqns j hj (by omega)]
      simpa [show ¬ 12 < j by omega] using (he j hj (by omega)).symm
    rw [h.over i hi,ht i hi]
  have hq (j : ℕ) (hj : j ∈ Finset.range 4) : q j = 0 := by
    rw [Finset.mem_range] at hj
    have hx := he (j+13) (by omega) (by omega)
    rw [← hr,h.eqns _ (by omega) (by omega),zero_add,ite_eq_left (by omega),Nat.add_sub_cancel] at hx
    have hn : (↑(3*(j+13):ℕ):K) ≠ 0 :=
      Good.natCast_nonzero (by omega) (by omega : 3*(j+13) < 61)
    exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero hn (pow_ne_zero 5 ha))
  rw [Finset.sum_eq_zero (fun j hj => by rw [hq j hj,mul_zero]),add_zero] at hc
  exact pow_ne_zero 14 hz hc

end J2.TripleClock
