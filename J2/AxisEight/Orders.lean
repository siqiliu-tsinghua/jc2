module

public import J2.AxisEight.Empty

/-! # Root orders of the individual terms of both missing rows -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

/-- A finite order, including the nonvanishing hypothesis needed for products. -/
structure At (z : K) (f : K[X]) (n : ℕ) : Prop where
  ne : f ≠ 0
  ord : rootMultiplicity z f = n

theorem at_root (z : K) (hf : f ≠ 0) : At z f (rootMultiplicity z f) := ⟨hf,rfl⟩

theorem At.mul (hf : At z f m) (hg : At z g n) : At z (f*g) (m+n) := by
  have hn := mul_ne_zero hf.ne hg.ne
  exact ⟨hn,by rw [rootMultiplicity_mul hn,hf.ord,hg.ord]⟩

theorem At.pow (hf : At z f m) (n : ℕ) : At z (f^n) (n*m) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    refine ⟨one_ne_zero,?_⟩
    simpa only [map_one] using rootMultiplicity_C (1:K) z
  | succ n ih => rw [pow_succ,add_mul,one_mul];exact ih.mul hf

theorem At.dvd (hf : At z f m) (hm : n ≤ m) : (X-C z)^n ∣ f := by
  rw [← le_rootMultiplicity_iff hf.ne,hf.ord]
  exact hm

theorem At.earliest (hf : At z f m) (he : f+g = 0) (hg : (X-C z)^(m+1) ∣ g) : False := by
  rw [show g = -f from eq_neg_of_add_eq_zero_right he,dvd_neg,
    ← le_rootMultiplicity_iff hf.ne,hf.ord] at hg
  omega

variable [CharZero K]

theorem at_num (z : K) (n : ℕ) (hn : 0 < n) : At z (n:K[X]) 0 := by
  refine ⟨by exact_mod_cast hn.ne',?_⟩
  simpa only [map_natCast] using rootMultiplicity_C (n:K) z

theorem At.step (hd : At z d m) (hr : At z r n) (hs : At z s l)
    (he : diff d r = (i+1:K[X])*d^2*s) : n ≤ l+m+1 := by
  have hh : (X-C z)^(m+n-1) ∣ diff d r := by
    have h₁ := hd.dvd le_rfl
    have h₂ := hr.dvd le_rfl
    unfold diff
    apply dvd_sub
    · apply dvd_trans (pow_dvd_pow _ (show m+n-1 ≤ m+(n-1) by omega))
      rw [pow_add]
      exact mul_dvd_mul h₁ (pow_sub_one_dvd_derivative_of_pow_dvd h₂)
    apply dvd_trans (pow_dvd_pow _ (show m+n-1 ≤ m-1+n by omega))
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h₁) _) h₂
  have hu := ((at_num z (i+1) (by omega)).mul (hd.pow 2)).mul hs
  rw [Nat.cast_succ] at hu
  rw [he,← le_rootMultiplicity_iff hu.ne,hu.ord] at hh
  omega

omit [CharZero K] in
theorem earliest5 {a b c d e : ℕ}
    (ha : At z A a) (hb : At z B b) (hc : At z H c) (hd : At z D d)
    (he' : At z E e) (he : A+B+H+D+E = 0) :
    (b ≤ a ∨ c ≤ a ∨ d ≤ a ∨ e ≤ a) ∧
    (a ≤ b ∨ c ≤ b ∨ d ≤ b ∨ e ≤ b) := by
    constructor
    · by_contra! hn
      exact ha.earliest (g := B+H+D+E) (by linear_combination he)
        (dvd_add (dvd_add (dvd_add (hb.dvd (by omega)) (hc.dvd (by omega))) (hd.dvd (by omega))) (he'.dvd (by omega)))
    · by_contra! hn
      exact hb.earliest (g := A+H+D+E) (by linear_combination he)
        (dvd_add (dvd_add (dvd_add (ha.dvd (by omega)) (hc.dvd (by omega))) (hd.dvd (by omega))) (he'.dvd (by omega)))

omit [CharZero K] in
theorem earliest7 {a b c d e f g : ℕ}
    (ha : At z A a) (hb : At z B b) (hc : At z H c) (hd : At z D d)
    (he' : At z E e) (hf : At z F f) (hg : At z G g) (he : A+B+H+D+E+F+G = 0) :
    (b ≤ a ∨ c ≤ a ∨ d ≤ a ∨ e ≤ a ∨ f ≤ a ∨ g ≤ a) ∧
    (a ≤ b ∨ c ≤ b ∨ d ≤ b ∨ e ≤ b ∨ f ≤ b ∨ g ≤ b) := by
    constructor
    · by_contra! hn
      exact ha.earliest (g := B+H+D+E+F+G) (by linear_combination he)
        (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (hb.dvd (by omega)) (hc.dvd (by omega))) (hd.dvd (by omega))) (he'.dvd (by omega))) (hf.dvd (by omega))) (hg.dvd (by omega)))
    · by_contra! hn
      exact hb.earliest (g := A+H+D+E+F+G) (by linear_combination he)
        (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (ha.dvd (by omega)) (hc.dvd (by omega))) (hd.dvd (by omega))) (he'.dvd (by omega))) (hf.dvd (by omega))) (hg.dvd (by omega)))

variable {ρ : ℕ → K[X]}

theorem at_two (z : K) : At z 2 0 := by simpa using at_num z 2 (by decide)
theorem at_three (z : K) : At z 3 0 := by simpa using at_num z 3 (by decide)
theorem at_four (z : K) : At z 4 0 := by simpa using at_num z 4 (by decide)
theorem at_five (z : K) : At z 5 0 := by simpa using at_num z 5 (by decide)
theorem at_six (z : K) : At z 6 0 := by simpa using at_num z 6 (by decide)

set_option maxHeartbeats 1600000 in
theorem row_bounds {u v i j k l s : ℕ}
    (h₅ : fifth b E A ρ = 0) (h₆ : sixth b E A ρ = 0)
    (hb : At z b n) (he : At z E u) (ha : At z A v)
    (h₂ : At z (ρ 2) i) (h₃ : At z (ρ 3) j) (h₄ : At z (ρ 4) k)
    (h₅' : At z (ρ 5) l) (h₆' : At z (ρ 6) s)
    (hij : i ≤ j+m+1) (hjk : j ≤ k+m+1) (hkl : k ≤ l+m+1) (hls : l ≤ s+m+1)
    (hv : v ≤ 1) (hn : 0 < n → 0 < m) :
    n ≤ m ∧ (n = m → m ≤ u+1 ∧ m ≤ v+2) := by
  obtain ⟨h₁,h₂'⟩ := earliest5
    ((((at_two z).mul he).mul ha).mul h₂)
    ((((at_three z).mul hb).mul (he.pow 2)).mul h₃)
    ((((at_three z).mul (hb.pow 2)).mul ha).mul h₃)
    ((((at_four z).mul (hb.pow 3)).mul he).mul h₄)
    ((hb.pow 5).mul h₅') h₅
  obtain ⟨h₃',h₄'⟩ := earliest7
    ((ha.pow 2).mul h₂)
    ((he.pow 3).mul h₃)
    (((((at_six z).mul hb).mul he).mul ha).mul h₃)
    ((((at_four z).mul (hb.pow 3)).mul ha).mul h₄)
    ((((at_six z).mul (hb.pow 2)).mul (he.pow 2)).mul h₄)
    ((((at_five z).mul (hb.pow 4)).mul he).mul h₅')
    ((hb.pow 6).mul h₆') h₆
  constructor
  · by_contra! hx
    have hm := hn (by omega)
    by_cases hy : n ≤ u
    · clear h₁ h₂' h₄'
      omega
    by_cases hz : v < u
    · clear h₂' h₃' h₄'
      omega
    clear h₃'
    omega
  rintro rfl
  have hu : n ≤ u+1 := by
    clear h₃'
    omega
  clear h₁ h₂' h₄'
  exact ⟨hu,by omega⟩

/-- The first row divides the derivative. Equality in a root order
leaves at most one missing order in the second row. -/
theorem root_bounds (hp : Bound (axis 0) P 3) (hq : Bound (axis 0) Q 4)
    (hj : jac P Q = MvPolynomial.C J*x K^6) (hj' : J ≠ 0)
    (hd : derivative (border P) = d) (hd' : d.natDegree = 26) (hdq : (border Q).natDegree = 36)
    (hb : coeffX P 1 ≠ 0) (he : coeffX P 2 ≠ 0) (ha : coeffX P 3 ≠ 0)
    (z : K) (hv : (coeffX P 3).rootMultiplicity z ≤ 1) :
    (coeffX P 1).rootMultiplicity z ≤ d.rootMultiplicity z ∧
    ((coeffX P 1).rootMultiplicity z = d.rootMultiplicity z →
      d.rootMultiplicity z ≤ (coeffX P 2).rootMultiplicity z+1 ∧
      d.rootMultiplicity z ≤ (coeffX P 3).rootMultiplicity z+2) := by
  have hn := ne_zero_of_natDegree_gt (show 0 < d.natDegree by omega)
  obtain ⟨h₅,h₆,hr⟩ := empty_rows hp hq hj hj' hd hn rfl
  have h (i : ℕ) (hi : i ≤ 7) := at_root z (numerator_ne hd' hdq hi)
  have hs (i : ℕ) (hi : i < 7) := (at_root z hn).step (h i (by omega)) (h (i+1) hi)
    (numerator_step d (border Q) i hi)
  refine row_bounds h₅ h₆ (at_root z hb) (at_root z he) (at_root z ha)
    (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide))
    (h 6 (by decide)) (hs 2 (by decide)) (hs 3 (by decide)) (hs 4 (by decide))
    (hs 5 (by decide)) hv ?_
  exact fun hz => (rootMultiplicity_pos hn).mpr (hr z ((rootMultiplicity_pos hb).mp hz))

end J2.AxisEight
