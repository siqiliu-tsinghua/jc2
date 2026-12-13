module

public import J2.Conjugate.Rows
public import J2.Light.Reflect

/-! # The change between direct and reversed second coefficients -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Conjugate
open Eleven

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K} {A S Z : Polynomial K}

def correction (c : K) (f : Polynomial K) :=
  C c*(X*(15*f-2*GD.radial f))

theorem correct (ha : A.natDegree ≤ 9) (hz : A.coeff 0 = 0) (hs : S.natDegree ≤ 9)
    (he : Z = reflect 9 S+correction c (reflect 9 A)) :
    (reflect 9 Z).natDegree ≤ 9 ∧
    X*reflect 9 Z = X*S+C c*(2*X*derivative A-3*A) := by
  let f := reflect 9 A
  let T := 15*f-2*GD.radial f
  have hf : f.natDegree ≤ 8 := by
    apply Nat.le_of_lt_succ
    apply GD.degree_drop (natDegree_reflect_le.trans (max_le le_rfl ha)) _ (by decide)
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,hz]
  have ht : T.natDegree ≤ 8 := by
    unfold T
    rw [← map_ofNat C (n := 15),← map_ofNat C (n := 2)]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hf)
      ((natDegree_C_mul_le ..).trans ((GD.radial_le ..).trans hf)))
  have hu : (X*T).natDegree ≤ 9 :=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le ht)
  have hv : Z.natDegree ≤ 9 := by
    rw [he]
    exact (natDegree_add_le ..).trans (max_le (natDegree_reflect_le.trans (max_le le_rfl hs))
      ((natDegree_C_mul_le ..).trans hu))
  refine ⟨natDegree_reflect_le.trans (max_le le_rfl hv),?_⟩
  have hr : reflect 9 T = 2*X*derivative A-3*A := by
    have hh := GD.reflect_radial (i := 9) (show f.natDegree ≤ 9 by omega)
    rw [show f = reflect 9 A from rfl,reflect_reflect] at hh
    unfold T f
    rw [← map_ofNat C (n := 15),← map_ofNat C (n := 2),reflect_sub,reflect_C_mul,
      reflect_C_mul,hh,reflect_reflect,map_ofNat,map_ofNat,GD.radial]
    push_cast
    ring
  have h₁ (p : Polynomial K) (h : p.natDegree ≤ 9) :
      reflect (1+9) p = X*reflect 9 p := by
    simpa only [one_mul,reflect_one,pow_one] using
      reflect_mul 1 p (F := 1) (by simp) h
  rw [← h₁ Z hv,he,reflect_add,h₁ _ (natDegree_reflect_le.trans (max_le le_rfl hs)),reflect_reflect]
  change X*S + reflect (1+9) (C c*(X*T)) = _
  rw [reflect_C_mul,reflect_mul _ _ natDegree_X.le (show T.natDegree ≤ 9 by omega),
    reflect_one_X,one_mul,hr]

structure Fit (c : K) (P W : Plane K) : Prop where
  bound : Bound (axis 1) W (↑(3:ℕ))
  base : slice W 0 = coeffX (direct 3 P) 0
  first : slice W 1 = coeffX (direct 3 P) 1
  second : slice W 2 = coeffX (direct 3 P) 2 + correction c (coeffX (direct 3 P) 0)

theorem Fit.impossible [CharZero K] [IsAlgClosed K] {γ : ℕ}
    (h : Data γ P Q R f J) (hc : c ≠ 0) (hw : Fit c P W)
    (v : Light.Probe K) (hv : Light.Deep 3 9 (v.app W)) : False := by
  have hb := project_bound P 3
  have hz : (border (project 3 P)).coeff 0 = 0 :=
    by simpa using project_vanish P (n := 3) (i := 0) (by decide)
  have ha : (border (project 3 P)).natDegree ≤ 9 := by
    simpa using hb.horizontal_degree 0
  have he := hw.second
  rw [direct_row _ (by decide),direct_row _ (by decide),coeffX_zero] at he
  obtain ⟨hd,hh⟩ := correct ha hz (hb.horizontal_degree 2) he
  apply rule h hc hh
  have hl := v.cubic (a := 3) (by decide) hw.bound hv
  rw [hw.base,hw.first,direct_row _ (by decide),direct_row _ (by decide),coeffX_zero] at hl
  have hp : (coeffX (project 3 P) 1).natDegree ≤ 9 := hb.horizontal_degree 1
  rw [mul_assoc,sq,← map_ofNat C (n := 3)]
  apply reflected_bound (m := 9+9) (n := 2*3)
  · exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add ha hd))) (natDegree_mul_le.trans (Nat.add_le_add hp hp)))
  rw [reflect_sub,reflect_C_mul,reflect_mul _ _ ha hd,reflect_mul _ _ hp hp,map_ofNat,
    ← mul_assoc,← sq,reflect_reflect]
  exact hl

end J2.Conjugate
