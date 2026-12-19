module

public import J2.ThreeEightyFour.TwelveInterpolate

/-! # Projective transport of the two congruences of the mixed moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B D M R T : K[X]} {c d r : K}


structure Relations (A L B R : K[X]) (v : K) : Prop where
  bd : B.natDegree ≤ 2
  rd : R.natDegree ≤ 2
  bn : B ≠ 0
  rn : R ≠ 0
  square : L ∣ B^2*A^5*derivative L-C v
  minor : A ∣ Twelve.minor A L B R

omit [IsAlgClosed K] [CharZero K] in
theorem nonzero_of_square (hl : L.natDegree = 3) (hv : v ≠ 0)
    (he : L ∣ B^2*A^5*derivative L-C v) : B ≠ 0 := by
  intro hn
  rw [hn] at he
  have hd : L ∣ C v := by simpa using he
  have := natDegree_le_of_dvd hd (C_ne_zero.mpr hv)
  simp [hl] at this

omit [IsAlgClosed K] [CharZero K] in
theorem Direction.relations (g : Direction A L B R v) (hl : L.natDegree = 3) :
    Relations A L B R v :=
  ⟨g.bd,g.rd,nonzero_of_square hl g.cn g.square,g.rn,g.square,g.minor⟩

omit [IsAlgClosed K] [CharZero K] in
theorem Relations.mul (g : Relations A L B R v) (ha : a ≠ 0) (hb : b ≠ 0) :
    Relations A L (C a*B) (C b*R) (a^2*v) := by
  refine ⟨by rw [natDegree_C_mul ha]; exact g.bd,by rw [natDegree_C_mul hb]; exact g.rd,
    mul_ne_zero (C_ne_zero.mpr ha) g.bn,mul_ne_zero (C_ne_zero.mpr hb) g.rn,?_,?_⟩
  · convert dvd_mul_of_dvd_right g.square (C a^2) using 1
    rw [map_mul,map_pow]
    ring
  · convert dvd_mul_of_dvd_right g.minor (C a*C b) using 1
    simp only [Twelve.minor,derivative_C_mul]
    ring

omit [IsAlgClosed K] [CharZero K] in
theorem Relations.change (g : Relations A L B R v) (a : K)
    (ht : T.natDegree = 1) (hd : derivative T = C d) :
    Relations (C a*A.comp T) (C a*L.comp T) (B.comp T) (R.comp T) (a^6*d*v) := by
  have hn {W : K[X]} (hw : W ≠ 0) : W.comp T ≠ 0 := by
    have ht' : T ≠ 0 := by rintro rfl; simp at ht
    apply leadingCoeff_ne_zero.mp
    rw [leadingCoeff_comp (by omega)]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hw)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr ht'))
  refine ⟨by rw [natDegree_comp,ht,mul_one]; exact g.bd,
    by rw [natDegree_comp,ht,mul_one]; exact g.rd,
    hn g.bn,hn g.rn,?_,?_⟩
  · obtain ⟨Z,hz⟩ := g.square
    refine ⟨C a^5*C d*Z.comp T,?_⟩
    have he := congrArg (fun p => comp p T) hz
    simp only [sub_comp,mul_comp,pow_comp,C_comp] at he
    simp only [derivative_C_mul,derivative_comp,hd,map_mul,map_pow]
    linear_combination C a^6*C d*he
  · obtain ⟨Z,hz⟩ := g.minor
    refine ⟨C a*C d^2*Z.comp T,?_⟩
    have he := congrArg (fun p => comp p T) hz
    simp only [Twelve.minor,derivative_mul,sub_comp,mul_comp,add_comp] at he
    simp [Twelve.minor,derivative_mul,derivative_comp,hd]
    linear_combination C a^2*C d^2*he

end J2.ThreeEightyFour.Twelve
