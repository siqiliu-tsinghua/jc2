module

public import J2.ThreeEightyFour.TwelveClock

/-! # Two missing terms in the expansion of a quartic to the power seven halves -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A R T : K[X]}

def series7 (L U : K[X]) : K[X] :=
  256*L^10+896*L^8*U+1120*L^6*U^2+560*L^4*U^3+70*L^2*U^4-7*U^5

omit [CharZero K] [IsAlgClosed K] in
theorem series7_bound (hl : L.natDegree = 2) (hf : f.natDegree ≤ 1) :
    (series7 L f ^ 2 - 256^2*L^6*(L^2+f)^7).natDegree ≤ 22 := by
  rw [show series7 L f ^ 2 - 256^2*L^6*(L^2+f)^7 =
    -(896*L^8*f^6 + 2816*L^6*f^7 + 2940*L^4*f^8 + 980*L^2*f^9) + 49*f^10 by
      unfold series7;ring]
  compute_degree; omega

omit [CharZero K] [IsAlgClosed K] in
theorem product_bound (h : (T^2-R^2).natDegree ≤ 23)
    (h₁ : 20 ≤ (T+R).natDegree) : (T-R).natDegree ≤ 3 := by
  by_cases hn : T-R = 0
  · simp [hn]
  have hp := ne_zero_of_natDegree_gt (show 0 < (T+R).natDegree by omega)
  rw [sq_sub_sq,natDegree_mul hp hn] at h
  omega

omit [IsAlgClosed K] in
theorem series7_mod (hl : L.natDegree = 2) (hf : f.natDegree ≤ 1)
    (hr : R.natDegree = 14) (hd : (R^2-(L^2+f)^7).natDegree ≤ 11) :
    ∃ A : K[X], A.natDegree ≤ 3 ∧ L^3 ∣ series7 L f - A := by
  let T := series7 L f
  let B := (256:K[X])*L^3*R
  have hB : B.natDegree = 20 := by
    have hn : L ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < L.natDegree)
    have hn' : R ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree)
    have h₀ : (256:K[X]) ≠ 0 := by norm_num
    rw [show B = _ from rfl,natDegree_mul (mul_ne_zero h₀ (pow_ne_zero 3 hn)) hn',
      natDegree_mul h₀ (pow_ne_zero _ hn),natDegree_pow,natDegree_ofNat,hl,hr]
  have hs : (T^2-B^2).natDegree ≤ 23 := by
    rw [show T^2-B^2 = (series7 L f^2 - 256^2*L^6*(L^2+f)^7)
        -256^2*L^6*(R^2-(L^2+f)^7) by unfold T B;ring]
    apply (natDegree_sub_le _ _).trans
    refine max_le (le_trans (series7_bound hl hf) (by decide)) ?_
    refine natDegree_mul_le.trans ?_
    have hh : ((256:K[X])^2*L^6).natDegree ≤ 12 := by compute_degree; omega
    omega
  have hv : L^3 ∣ B := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  by_cases ht : 20 ≤ (T+B).natDegree
  · exact ⟨T-B,product_bound hs ht,by change L^3 ∣ T-(T-B);simpa using hv⟩
  have hh := natDegree_sub_le (T+B) (T-B)
  rw [show T+B-(T-B) = C 2*B by rw [map_ofNat];ring,natDegree_C_mul (by norm_num : (2:K) ≠ 0),
    hB] at hh
  refine ⟨T-(-B),product_bound (by rw [neg_sq];exact hs) (by rw [← sub_eq_add_neg];omega),?_⟩
  change L^3 ∣ T-(T- -B)
  simpa using hv

omit [IsAlgClosed K] in
theorem series7_rem (hl : L.natDegree = 2) (hf : f.natDegree ≤ 1)
    (ha : A.natDegree ≤ 1) (hp : L ∣ f^4-A)
    (hr : R.natDegree = 14) (hd : (R^2-(L^2+f)^7).natDegree ≤ 11) :
    (70*L^2*A-7*f^5).natDegree ≤ 3 := by
  obtain ⟨B,hb,he⟩ := series7_mod hl hf hr hd
  obtain ⟨U,hu⟩ := hp
  have hv : L^3 ∣ 70*L^2*A-7*f^5-B := by
    obtain ⟨V,hV⟩ := he
    refine ⟨V-(256*L^7+896*L^5*f+1120*L^3*f^2+560*L*f^3+70*U),?_⟩
    unfold series7 at hV
    linear_combination hV-70*L^2*hu
  by_cases hh : 70*L^2*A-7*f^5-B = 0
  · rwa [sub_eq_zero.mp hh]
  have ht := natDegree_le_of_dvd hv hh
  rw [natDegree_pow,hl] at ht
  have hl' : (70*L^2*A-7*f^5-B).natDegree ≤ 5 := by compute_degree;omega
  omega

end J2.ThreeEightyFour.Twelve
