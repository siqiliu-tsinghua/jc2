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

theorem amplitude (h : Chart (center z P) (center z Q) 2 3 3 7 1)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^3)
    (hj : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) P Q = MvPolynomial.C J*x K^((2+3)*3-7))
    (hJ : J ≠ 0) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z Q) (center z P^3) 3 120 8 v) :
    4*β^2*v*(eval z (derivative f))^2 = α^2*J := by
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 2 1) (by decide)
  have hj' : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((2+3)*3-7) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 3) (d := 1) (path.keep hj') rfl (by decide) rfl
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.power_path (by decide) path).power_leading (n := 2*1)
    (by decide) t.ap t.bp t.second t.first (by decide) (by decide) hb
  have h₀ := Poles.simple_cube (A := initialCol U 2 1 (2*1)) (B := initialCol V 2 1 (3*1))
    ha hb hJ (by simpa using he) hd hr hdv
  obtain ⟨ha',hn⟩ := TwoHundred.simple_top hp hz
  have hb' := (TwoHundred.simple_top hq hz).1
  change (border (center z P)).coeff (2*1) = _ at ha'
  change (border (center z Q)).coeff (3*1) = _ at hb'
  change 4*v*(initialCol V 2 1 (3*1)).coeff (3*1)^2 =
    (initialCol U 2 1 (2*1)).coeff (2*1)^2*J at h₀
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₀
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  linear_combination h₀

end J2.TwoSixteen
