module

public import J2.Axes

/-!
# Propagating the degree ratio over the weight directions

Look at the product PQ. At the first change of face the old extremal
terms for both factors still lie on their respective faces. The maximum
of the target weight on the new product face has increased. This gives
a finite induction, including all intervening mixed signs.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
  {w v : Weight} {a b c d y z : ℤ} {r s : ℕ} {i : Fin 2}

theorem Keller.gap (h : Keller P Q) (hn : ¬ IsAuto P Q)
    (hp : Top w P a) (hq : Top w Q b) (hi : 0 < w i) :
    w 0 + w 1 < a+b := by
  have hg (j : Fin 2) (hj : 0 < w j) : w j ≤ a ∧ w j ≤ b :=
    ⟨h.axis_le hn hp.bound _ hj,
      h.swap.axis_le (mt (isAuto_swap _ _).mp hn) hq.bound _ hj⟩
  obtain ⟨hua,hub⟩ := hg i hi
  have he : i = 0 ∨ i = 1 := by omega
  have hh : w i = w 0 ∨ w i = w 1 := he.imp (congrArg w) (congrArg w)
  rcases lt_trichotomy (w 0) (w 1) with hlt|heq|hgt
  · have hh := hg 1 (by omega)
    omega
  · have hm : 1 < P.totalDegree := lt_of_not_ge fun hl => hn (h.of_linear_left hl)
    obtain ⟨m,hmem,hdeg⟩ := (top_ordinary hp.nonzero).realized
    rw [wt_ordinary,degree_pair,Nat.cast_add] at hdeg
    have hh := hp.bound m hmem
    rw [wt_pair,heq,← add_mul,hdeg] at hh
    have hgt := lt_mul_of_one_lt_left (show 0 < w 1 by omega)
      (show (1 : ℤ) < P.totalDegree by omega)
    omega
  · have hh := hg 0 (by omega)
    omega

/-- An equality of leading powers forces the same ratio on the extrema
within each face in any other direction, even a negative one. -/
theorem Keller.ratio_subface (h : Keller P Q) (hn : ¬ IsAuto P Q)
    (hp : Top w P a) (hq : Top w Q c)
    (hf : Top v (face w a P) b) (hg : Top v (face w c Q) d) (hi : 0 < w i)
    (hs : 0 < s) (he : (s : ℤ)*a = r*c) :
    (s : ℤ)*b = r*d := by
  have ha := hi.trans_le (h.axis_le hn hp.bound _ hi)
  have hj := h.face_jac_zero hp.bound hq.bound (h.gap hn hp hq hi)
  have hmul : s • a = r • c := by simpa only [nsmul_eq_mul] using he
  have hne : s • a ≠ 0 := by
    rw [nsmul_eq_mul]
    exact (mul_pos (by omega : (0 : ℤ) < s) ha).ne'
  obtain ⟨k,hk,hpow⟩ := proportional_powers (homogeneous_face _ _ _)
    (homogeneous_face _ _ _) hp.ne hq.ne hj hmul hne
  have ht := hg.pow r
  rw [hpow] at ht
  exact ((hf.pow s).C_mul hk).unique ht

theorem Keller.ratio_move (h : Keller P Q) (hn : ¬ IsAuto P Q)
    (hP : Top v P y) (hQ : Top v Q z) (hv : 0 < v i)
    (hp : Top w P a) (hq : Top w Q c)
    (hf : Top v (face w a P) b) (hg : Top v (face w c Q) d)
    (hw : 0 < w i) (hs : 0 < s) (he : (s : ℤ)*a = r*c) :
    (s : ℤ)*y = r*z := by
  induction hnum : (y+z-(b+d)).toNat using Nat.strong_induction_on generalizing w a b c d with
  | h n ih =>
    have he' := h.ratio_subface hn hp hq hf hg hw hs he
    have h₁ := hP.subface_le hf
    have h₂ := hQ.subface_le hg
    by_cases hh : y+z ≤ b+d
    · rw [show y = b by omega, show z = d by omega]
      exact he'
    have hbound : ¬Bound v (P*Q) (b+d) := fun hz => hh ((hP.mul hQ).le hz)
    obtain ⟨u,t,hu,ht,hb,m,hm,hm'⟩ :=
      (hp.mul hq).bound.next (hp.refine_mul hq hf hg).bound hbound
    obtain ⟨hp',hq'⟩ := hp.upper_next hq hf hg hb
    obtain ⟨b',hf'⟩ := top_exists v hp'.ne
    obtain ⟨d',hg'⟩ := top_exists v hq'.ne
    have hle := (hp'.refine_mul hq' hf' hg').bound
    rw [show u*a+t*b+(u*c+t*d) = u*(a+c)+t*(b+d) by ring] at hle
    have hlt := hm'.trans_le (hle m hm)
    have hpos : 0 < blend w v u t i := add_pos (mul_pos hu hw) (mul_pos ht hv)
    have heq : (s : ℤ)*(u*a+t*b) = r*(u*c+t*d) := by
      linear_combination u*he + t*he'
    exact ih (y+z-(b'+d')).toNat (by omega) hp' hq' hf' hg' hpos heq rfl

theorem Keller.ratio (h : Keller P Q) (hn : ¬ IsAuto P Q) (hp : Top w P a)
    (hq : Top w Q c) (hw : 0 < w i) (hs : 0 < s)
    (he : s*P.totalDegree = r*Q.totalDegree) : (s : ℤ)*a = r*c := by
  have hP := top_ordinary hp.nonzero
  have hQ := top_ordinary hq.nonzero
  obtain ⟨b,hf⟩ := top_exists w hP.ne
  obtain ⟨d,hg⟩ := top_exists w hQ.ne
  exact h.ratio_move hn hp hq hw hP hQ hf hg (by simp [ordinary]) hs (by exact_mod_cast he)

theorem DegreeData.ratio {m n g : ℕ} (hd : DegreeData m n g r s) : s*m = r*n := by
  rw [hd.left,hd.right]; ring

theorem DegreeData.left_pos {m n g : ℕ} (hd : DegreeData m n g r s) : 0 < r :=
  Nat.zero_lt_of_lt hd.one_lt

theorem DegreeData.right_pos {m n g : ℕ} (hd : DegreeData m n g r s) : 0 < s :=
  hd.left_pos.trans hd.lt

theorem split_coprime_weight (hr : 0 < r) (hcop : Nat.Coprime r s)
    (ha : 0 < a) (he : (s : ℤ)*a = r*c) :
    ∃ t : ℕ, 0 < t ∧ a = r*(t:ℤ) ∧ c = s*(t:ℤ) := by
  have hd : (r : ℤ) ∣ s*a := ⟨c,he⟩
  rw [← Int.toNat_of_nonneg ha.le] at hd
  have hd' : r ∣ s*a.toNat := by exact_mod_cast hd
  obtain ⟨t,ht⟩ := hcop.dvd_of_dvd_mul_left hd'
  have ht' : a = r*(t : ℤ) := by
    rw [← Nat.cast_mul, ← ht, Int.toNat_of_nonneg ha.le]
  refine ⟨t,Nat.pos_of_ne_zero (fun hz => by simp [hz] at ht'; omega),ht',?_⟩
  apply mul_left_cancel₀ (show (r:ℤ) ≠ 0 by omega)
  rw [← he,ht']
  ring

theorem MinBad.weights (h : MinBad P Q) {g : ℕ}
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hw : 0 < w i)
    (hp : Top w P a) (hq : Top w Q c) :
    ∃ t : ℕ, 0 < t ∧ a = r*(t:ℤ) ∧ c = s*(t:ℤ) :=
  split_coprime_weight hd.left_pos hd.coprime
    (hw.trans_le (h.keller.axis_le h.bad hp.bound _ hw))
    (h.keller.ratio h.bad hp hq hw hd.right_pos hd.ratio)

theorem MinBad.common (h : MinBad P Q) {g : ℕ}
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hw : 0 < w i) :
    ∃ t : ℕ, 0 < t ∧ Top w P (r*(t:ℤ)) ∧ Top w Q (s*(t:ℤ)) ∧
      CommonPower w t (face w (r*(t:ℤ)) P) (face w (s*(t:ℤ)) Q) r s := by
  obtain ⟨a,hp⟩ := top_exists w (nonzero_of_jac_ne h.keller.swap.jac_ne)
  obtain ⟨c,hq⟩ := top_exists w (nonzero_of_jac_ne h.keller.jac_ne)
  obtain ⟨t,ht,rfl,rfl⟩ := h.weights hd hw hp hq
  exact ⟨t,ht,hp,hq,h.keller.commonPower (by omega) hd.left_pos hd.right_pos
    hd.coprime hp hq (h.keller.gap h.bad hp hq hw)⟩

end J2
