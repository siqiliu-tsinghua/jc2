module

public import J2.Local.Paired
public import J2.Local.Column

/-! # Two bounds on horizontal degree, including coincident directions -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {w v : Weight}
  {m n k : ℕ} {b c : K}

/-- Exact substitution on every layer, even below the leading face. -/
theorem homogeneous_face_subst (hu : IsWeightedHomogeneous w U (v 0))
    (hv : IsWeightedHomogeneous w V (v 1)) (a : ℤ) (P : Plane K) :
    face w a (subst U V P) = subst U V (face v a P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hh : IsWeightedHomogeneous v (monomial d (P.coeff d)) (wt v d) :=
    isWeightedHomogeneous_monomial v d _ rfl
  have he := homogeneous_subst hh hu hv
  by_cases ha : a = wt v d
  · rw [ha,he.weightedHomogeneousComponent_same,hh.weightedHomogeneousComponent_same]
  · rw [he.weightedHomogeneousComponent_ne _ ha,hh.weightedHomogeneousComponent_ne _ ha,map_zero]

def tilt (z : K) : Plane K →ₐ[K] Plane K := subst (x K) (shiftY 1 z)

theorem tilt_add (b c : K) (P : Plane K) : tilt b (tilt c P) = tilt (b+c) P := by
  rw [tilt,tilt,tilt,subst_subst,subst_x]
  simp [shiftY,add_mul,add_assoc]

@[simp] theorem tilt_zero (P : Plane K) : tilt 0 P = P := by simp [tilt,shiftY]

@[simp] theorem border_tilt (z : K) (P : Plane K) : border (tilt z P) = border P := by
  rw [tilt,border_subst]; simp [shiftY]

theorem Bound.tilt {a : ℤ} (h : Bound w P a) (hw : w 0 ≤ w 1) (z : K) :
    Bound w (J2.tilt z P) a :=
  h.subst (bound_x _ _) (bound_shiftY (by simpa using hw) z)

theorem faceCol_tilt (z : K) (P : Plane K) (a : ℤ) :
    faceCol (dir 1 1) a (tilt z P) =
    (faceCol (dir 1 1) a P).comp (Polynomial.X+Polynomial.C z) := by
  have hx := isWeightedHomogeneous_X K (dir 1 1) 0
  have hy : IsWeightedHomogeneous (dir 1 1) (shiftY 1 z) (dir 1 1 1) := by
    rw [shiftY,pow_one]
    exact (isWeightedHomogeneous_X K (dir 1 1) 1).add (hx.C_mul z)
  rw [faceCol,tilt,homogeneous_face_subst (v := dir 1 1) hx hy,col_subst]
  simp [faceCol,shiftY]

/-- Two roots give the same horizontal bound in both frames. A double root
instead gives a bound on twice the horizontal degree plus the vertical one. -/
structure Rim (m : ℕ) (P : Plane K) (d : K) : Prop where
  width : Bound (axis 0) P m
  other : Bound (axis 0) (tilt d P) m
  same : d = 0 → Bound (dir 2 1) P (2*m)

theorem rim_same (h : Bound (dir 2 1) P (2*m)) : Rim m P 0 := by
  have hb : Bound (axis 0) P m := by
    intro d hd
    have hh := h d hd
    rw [wt_dir] at hh
    rw [wt_axis]
    omega
  exact ⟨hb,by simpa,fun _ => h⟩

theorem rim_distinct (hn : c ≠ b) (hp : Bound (axis 0) (tilt b P) m)
    (hq : Bound (axis 0) (tilt c P) m) : Rim m (tilt b P) (c-b) :=
  ⟨hp,by rwa [tilt_add,sub_add_cancel],fun h => (hn (sub_eq_zero.mp h)).elim⟩

open Polynomial in
theorem two_blocks [IsAlgClosed K] {f : Polynomial K} (hm : 0 < m)
    (hd : f.natDegree = 2*m) (hdv : ∀ z : K, m ∣ f.rootMultiplicity z) :
    (∃ b : K, f.rootMultiplicity b = 2*m) ∨
    ∃ b c : K, c ≠ b ∧ f.rootMultiplicity b = m ∧ f.rootMultiplicity c = m := by
  by_cases hi : ∃ b : K, f.rootMultiplicity b = 2*m
  · exact .inl hi
  have hn : f ≠ 0 := fun hz => by rw [hz,natDegree_zero] at hd; omega
  have ho : ∀ z : K, f.IsRoot z → f.rootMultiplicity z = m := by
    intro z hz
    have hp := (rootMultiplicity_pos hn).mpr hz
    have hu := (order_le_degree f z).trans_eq hd
    have ht : f.rootMultiplicity z ≠ 2*m := fun he => hi ⟨z,he⟩
    obtain ⟨k,hk⟩ := hdv z
    have : k < 2 := lt_of_mul_lt_mul_left (by rw [← hk]; omega : m*k < m*2) (Nat.zero_le m)
    interval_cases k <;> simp_all only [mul_zero,mul_one,lt_self_iff_false]
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root f (degree_ne_of_natDegree_ne (n := 0) (by omega))
  obtain ⟨g,hg,hn'⟩ := order_factor hn b
  have hn'' : g ≠ 0 := fun hz => hn (by rw [hg,hz,mul_zero])
  rw [ho b hb] at hg
  have he := hd
  rw [hg,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hn'',natDegree_pow,
    natDegree_X_sub_C,mul_one] at he
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root g (degree_ne_of_natDegree_ne (n := 0) (by omega))
  refine .inr ⟨b,c,fun e => hn' (e ▸ hc),ho b hb,ho c ?_⟩
  rw [IsRoot,hg,Polynomial.eval_mul,(show g.eval c = 0 from hc),mul_zero]

variable [CharZero K] [IsAlgClosed K]

theorem two_rims (hm : 0 < m) (hn : 0 < n)
    (hd : (faceCol (dir 1 1) (↑(2*m:ℕ)) P).natDegree = 2*m)
    (hh : ∀ b : K, Top (dir 1 1) (tilt b P) (↑(2*m:ℕ)) ∧ Blocks (tilt b P) m m ∧
      Guides (tilt b P) m (tilt b Q) n n ∧ tilt b Q ≠ 0) :
    ∃ b d : K, Rim m (tilt b P) d ∧ Rim n (tilt b Q) d := by
  let f := faceCol (dir 1 1) (↑(2*m:ℕ)) P
  have hdv : ∀ z : K, m ∣ f.rootMultiplicity z := by
    have ⟨ht,hb,_⟩ := hh 0
    rw [tilt_zero] at ht hb
    exact hb (by decide) (by decide) (by rw [dir_zero,one_mul]; omega) ht
  have hb : ∀ (z : K) (p : ℕ), 0 < p → f.rootMultiplicity z = p*m →
      Bound (dropWeight p) (tilt z P) (p*(m:ℤ)) ∧ Bound (dropWeight p) (tilt z Q) (p*(n:ℤ)) := by
    intro z p hp he
    obtain ⟨ht,hb,hg,hQ⟩ := hh z
    apply hb.both hg (by omega) (by omega) ht (by omega) hm hp _ hQ
    rw [faceCol_tilt,Polynomial.rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,
      Polynomial.comp_X,← Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact he
  rcases two_blocks hm hd hdv with ⟨b,he⟩|⟨b,c,hc,hb',hc'⟩
  · obtain ⟨hp,hq⟩ := hb b 2 (by decide) he
    exact ⟨b,0,rim_same (by exact hp),rim_same (by exact hq)⟩
  · have hw : dropWeight 1 = axis 0 := by
      funext i; fin_cases i <;> decide
    have hw' (z : K) (hz : f.rootMultiplicity z = m) := hb z 1 (by decide) (by rwa [one_mul])
    have h₁ := hw' b hb'
    have h₂ := hw' c hc'
    rw [hw,Nat.cast_one,one_mul,one_mul] at h₁ h₂
    exact ⟨b,c-b,rim_distinct hc h₁.1 h₂.1,rim_distinct hc h₁.2 h₂.2⟩

end J2
