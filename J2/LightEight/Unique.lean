module

public import J2.LightEight.Top
public import J2.LightEight.Lower

/-! # Six moments and the endpoint values determine the cubic uniquely -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}
variable {B D L : K[X]}

theorem Table.cubic_data (o : Table w b t E F G H) :
    Cubic w b t E (row₂ w F G) (row₃ w F G H) 0 :=
  ⟨fun _ => o.row21,fun _ => o.row32,o.row43,o.rowX,o.rowY⟩

private theorem cut_two (hd : F.natDegree ≤ n+2) (hk : n+5 = 2*k)
    (h : ∀ i < 2, rho k (axis w^(2+i)*F) = 0) : F.natDegree ≤ n := by
  have hh : ((X-C w)^2*F).natDegree < 2*k := by
    compute_degree
    all_goals omega
  apply short_of_shift (i := 2) (w := w)
  apply trimAt (j := 2) (w := w) hh (by omega)
  intro i hi
  rw [← mul_assoc,← pow_add,Nat.add_comm]
  exact h i hi

private theorem diff (h : rho k (Z*D+L) = 0) (g : rho k (Z*F+L) = 0) :
    rho k (Z*(D-F)) = 0 := by
  rw [mul_sub,map_sub]
  rw [map_add] at h g
  exact sub_eq_zero.mpr (add_right_cancel (h.trans g.symm))

theorem Cubic.unique (o : Cubic w b t E B D a) (m : Cubic w b t E B F c)
    (hd : D.natDegree ≤ 7) (hf : F.natDegree ≤ 7)
    (h₀ : D.eval 0 = F.eval 0) (h₁ : D.eval 1 = F.eval 1) :
    D = F ∧ a = c := by
  have ht : (D-F).natDegree ≤ 7 := (natDegree_sub_le _ _).trans (max_le hd hf)
  have h5 : (D-F).natDegree ≤ 5 := cut_two (w := w) (k := 5) ht rfl
    (fun i hi => diff (o.high i hi) (m.high i hi))
  have h3 : (D-F).natDegree ≤ 3 := cut_two (w := w) (k := 4) h5 rfl
    (fun i hi => diff (o.middle i hi) (m.middle i hi))
  have h1 : (D-F).natDegree ≤ 1 := by
    apply cut_two (w := w) (k := 3) h3 rfl
    intro i hi
    interval_cases i
    · exact diff o.mixed m.mixed
    exact diff o.low m.low
  have he : D = F := sub_eq_zero.mp (by rw [linear_ends h1]; simp [ends,chord,h₀,h₁])
  subst F
  exact ⟨rfl,o.extra.symm.trans m.extra⟩

end J2.LightEight
