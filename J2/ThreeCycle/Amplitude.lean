module

public import J2.ThreeCycle.Simple
public import J2.TwoHundred.Contribution
public import J2.OneFifty.Terminal
public import J2.Poles.EndForm

/-! # Two aligned residues at a simple root of the sixfold split -/

@[expose] public section
noncomputable section
namespace J2.ThreeCycle
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
    {J z v w α β : K} {f : Polynomial K}

theorem at_root (h : Chart (center z P) (center z Q) 2 3 3 5 1)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^3)
    (hj : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) P Q = MvPolynomial.C J*x K^10)
    (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z P) (center z Q) 2 120 5 v)
    (hw : Value (center z P) (center z (Q^3)) 2 120 20 w) :
    6*α^3*v^2*(eval z (derivative f))^3 = J*β ∧ 3*w = -J*v^2 := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (by decide +kernel)
    (by decide : Nat.Coprime 5 2) (by decide)
  have hj' : localJac (↑(2*3:ℕ)) (↑(3*3:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^10 := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 3) (d := 1) (path.keep hj') rfl (by decide) rfl
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hR,hv',hr⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) ha
  rw [map_pow] at hw
  obtain ⟨S,hS,hw',hs⟩ := (hw.power_shifts (by decide) path).power_leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) ha
  have ht := simple (A := initialCol U 5 2 (2*1)) (B := initialCol V 5 2 (3*1))
    ha hb (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide)) (by simpa using he)
    hR hv' hr hS hw' hs
  obtain ⟨ha',hn⟩ := TwoHundred.simple_top hp hz
  have hb' := (TwoHundred.simple_top hq hz).1
  have h₁ := ht.1
  change 6*(initialCol U 5 2 (2*1)).coeff (2*1)^3*v^2 =
    J*(initialCol V 5 2 (3*1)).coeff (3*1) at h₁
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₁
  refine ⟨mul_left_cancel₀ (pow_ne_zero 3 hn) ?_,ht.2⟩
  linear_combination h₁

end J2.ThreeCycle
