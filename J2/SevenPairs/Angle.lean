module

public import J2.SevenPairs.Moment
public import J2.Approx.Transport
public import J2.Residue.UnitLeading
public import J2.TwoHundred.Contribution
public import J2.FiveOrbit.Weight

/-! # The linear term at a simple cubic terminal edge -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

omit [IsAlgClosed K] in
theorem endpoint (ha : f.natDegree = 3)
    (ha₀ : f.coeff 0 = 0) (ha₂ : f.coeff 2 = 0)
    (hb₁ : g.coeff 1 = 0) (hb₃ : g.coeff 3 = 0)
    (he : 3*f*derivative g-4*derivative f*g = C u) :
    9*(f.coeff 3)^2*u = -8*(f.coeff 1)^3*g.coeff 4 := by
  have a₄ : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have a₅ : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e₄ := congrArg (fun p : K[X] => p.coeff 4) he
  have e₂ := congrArg (fun p : K[X] => p.coeff 2) he
  have e₀ := congrArg (fun p : K[X] => p.coeff 0) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₄ e₂ e₀
  norm_num [ha₀,ha₂,hb₁,hb₃,a₄,a₅] at e₄ e₂ e₀
  linear_combination -9*(f.coeff 3)^2*e₀+3*f.coeff 1*f.coeff 3*e₂+f.coeff 1^2*e₄

theorem weighted_linear (path : Shifts 3 4 5 1 (center z P) Q U V)
    (hp : Starts U (3*1)) (t : Tie U V 3 4 1 3 2)
    (hg : (border G).eval z ≠ 0) (he : G*P-T^3 = x K^3*W) :
    (border G).eval z * (initialCol U 3 2 (3*1)).coeff 1 =
      (derivative (border W)).eval z := by
  obtain ⟨φ,hp',_,hx,hb'⟩ := path.transport
  let D := φ (center z G)
  have hD : (border D).eval 0 = (border G).eval z := by
    rw [show D = _ from rfl,hb',border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]
  have hn := hD.trans_ne hg
  have hu : Starts D 0 := ⟨fun h => hn (by rw [h,eval_zero]),xt_zero hn⟩
  have hv : Bound (inward ↑(3:ℕ) ↑(2:ℕ)) D (-((↑(3:ℕ):ℤ)*↑(0:ℕ))) := by
    simpa using nonpos D 3 2
  have he' : D*U-φ (center z T)^3 = x K^3*φ (center z W) := by
    have h := congrArg φ (congrArg (center z) he)
    rw [map_sub,map_mul,map_pow,map_mul,map_pow,show center z (x K) = x K by simp [center],
      map_sub,map_mul,hp',map_pow,map_mul,map_pow,hx] at h
    exact h
  obtain ⟨p,_,hg',_,hb⟩ := terminal_rows (n := 3) (m := 1) (hu.mul hp)
    (hv.inward_mul t.first) (by decide) (by decide) t.ap t.bp t.coprime (by decide) he'
  have h₀ := hg' 0 (by decide) (by decide)
  have hj : (p^3).coeff 1 = 0 := by
    rw [show p^3 = (p*p)*p by ring]
    simp [coeff_product,Finset.sum_range_succ,h₀]
  have hh := hb 1 (by decide)
  change (initialCol (D*U) 3 2 (0+3*1)).coeff 1-_ = _ at hh
  have hunit : initialCol D 3 2 0 = C ((border D).eval 0) := by
    simpa [center] using Residue.initial_unit (z := 0) D t.ap t.bp
  rw [(hv.initial_mul t.first).2,hunit,hD,coeff_C_mul,hj,sub_zero,hb',
    border_center] at hh
  rw [hh]
  have hh' := congrArg (eval 0) (derivative_comp (border W) (X+C z))
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hh'
  simpa using hh'

theorem weighted_simple (h : Chart (center z P) (center z Q) 3 4 2 5 1)
    (hp : border P = f^3) (hq : border Q = f^4)
    (hj : localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) P Q = MvPolynomial.C J*x K^((3+4)*2-5))
    (hz : f.rootMultiplicity z = 1) (hg : (border G).eval z ≠ 0) (hw : G*P-T^3 = x K^3*W) :
    (derivative (border W)).eval z ^ 3 = (border G).eval z ^ 3 * (-(9*J/4))*((derivative f).eval z)^2 := by
  obtain ⟨U,V,path,h',t⟩ := TwoHundred.single h
  have hj' : localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((3+4)*2-5) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 2) (d := 1) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have h₀ := endpoint (f := initialCol U 3 2 (3*1)) (g := initialCol V 3 2 (4*1)) ha
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (u := 2*J) (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using he)
  obtain ⟨ha',hn⟩ := TwoHundred.simple_top (P := P) (r := 3) (α := 1) (by simpa using hp) hz
  have hb' := (TwoHundred.simple_top (P := Q) (r := 4) (α := 1) (by simpa using hq) hz).1
  change (border (center z P)).coeff (3*1) = _ at ha'
  change (border (center z Q)).coeff (4*1) = _ at hb'
  change 9*(initialCol U 3 2 (3*1)).coeff (3*1)^2*(2*J) =
    -8*(initialCol U 3 2 (3*1)).coeff 1^3*(initialCol V 3 2 (4*1)).coeff (4*1) at h₀
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₀
  rw [← weighted_linear path h'.first t hg hw]
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  linear_combination (border G).eval z ^ 3*h₀/8

theorem simple (h : Chart (center z P) (center z Q) 3 4 2 5 1)
    (hp : border P = f^3) (hq : border Q = f^4)
    (hj : localJac (↑(3*2:ℕ)) (↑(4*2:ℕ)) P Q = MvPolynomial.C J*x K^((3+4)*2-5))
    (hz : f.rootMultiplicity z = 1) (hw : P-T^3 = x K^3*W) :
    (derivative (border W)).eval z ^ 3 = -(9*J/4)*((derivative f).eval z)^2 := by
  simpa using weighted_simple (G := 1) h hp hq hj hz (by simp) (by simpa using hw :
    (1:Plane K)*P-T^3 = x K^3*W)

end J2.SevenPairs
