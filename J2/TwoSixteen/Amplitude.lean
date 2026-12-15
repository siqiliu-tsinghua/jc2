module

public import J2.Poles.SimpleCube
public import J2.OneFifty.Terminal
public import J2.TwoHundred.Contribution

/-! # A common scale for the three simple contributions -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {α β J z v : K} {f : Polynomial K}

/-- The terminal cut controls the scale through the remaining degree `3-i`. -/
theorem amplitude_at {i c : ℕ} (hc : c = 7 ∨ c = 11) (hi : c+4*i = 15)
    (h : Chart (center z P) (center z Q) 2 3 3 c 1)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^3)
    (hj : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) P Q = MvPolynomial.C J*x K^((2+3)*3-c))
    (hJ : J ≠ 0) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z Q) (center z P^3) 3 120 (4*i) v) :
    4*β^2*v*(eval z (derivative f))^2 = α^2*(J/↑(3-i:ℕ)) := by
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by rcases hc with rfl|rfl <;> decide +kernel) (by simp : Nat.Coprime i 1)
      (by omega)
  have hj' : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((2+3)*3-c) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 3) (d := 3-i) (path.keep hj') (by omega) (by omega) (by omega)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.power_path (by decide) path).power_leading (n := 2*1)
    (by decide) t.ap t.bp t.second t.first (by omega) (by omega) hb
  have h₀ := Poles.simple_cube (A := initialCol U i 1 (2*1)) (B := initialCol V i 1 (3*1))
    ha hb (div_ne_zero hJ (Nat.cast_ne_zero.mpr (by omega : 3-i ≠ 0)))
    (by simpa using he) hd hr hdv
  obtain ⟨ha',hn⟩ := TwoHundred.simple_top hp hz
  have hb' := (TwoHundred.simple_top hq hz).1
  change (border (center z P)).coeff (2*1) = _ at ha'
  change (border (center z Q)).coeff (3*1) = _ at hb'
  change 4*v*(initialCol V i 1 (3*1)).coeff (3*1)^2 =
    (initialCol U i 1 (2*1)).coeff (2*1)^2*(J/↑(3-i:ℕ)) at h₀
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₀
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  linear_combination h₀

theorem amplitude (h : Chart (center z P) (center z Q) 2 3 3 7 1)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^3)
    (hj : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) P Q = MvPolynomial.C J*x K^((2+3)*3-7))
    (hJ : J ≠ 0) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z Q) (center z P^3) 3 120 8 v) :
    4*β^2*v*(eval z (derivative f))^2 = α^2*J := by
  simpa using amplitude_at (i := 2) (Or.inl rfl) (by decide) h hp hq hj hJ hz hv

end J2.TwoSixteen
