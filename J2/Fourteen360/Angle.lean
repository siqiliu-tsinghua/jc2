module

public import J2.Fourteen360.Weight
public import J2.FiveOrbit.Weight
public import J2.TwoHundred.Contribution
public import J2.Approx.Transport
public import J2.SevenPairs.Interpolation

/-! # Evaluation of the square error at each simple terminal point -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {r k i j m n : ℕ}

open Approx

omit [IsAlgClosed K] in
private theorem endpoint (ha : f.natDegree = 2)
    (ha₁ : f.coeff 1 = 0) (hb₀ : g.coeff 0 = 0) (hb₂ : g.coeff 2 = 0)
    (hb₄ : g.coeff 4 = 0)
    (he : 2*f*derivative g-5*derivative f*g = C u) :
    8*(f.coeff 2)^2*u = 30*(f.coeff 0)^3*g.coeff 5 := by
  have a₃ : f.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have a₄ : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have a₅ : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e₄ := congrArg (fun p : K[X] => p.coeff 4) he
  have e₂ := congrArg (fun p : K[X] => p.coeff 2) he
  have e₀ := congrArg (fun p : K[X] => p.coeff 0) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₄ e₂ e₀
  norm_num [ha₁,hb₀,hb₂,hb₄,a₃,a₄,a₅] at e₄ e₂ e₀
  linear_combination -8*(f.coeff 2)^2*e₀-2*f.coeff 0*f.coeff 2*e₂-3*(f.coeff 0)^2*e₄

theorem constant (path : Shifts 2 5 5 1 (center z P) Q U V)
    (hp : Starts U (2*1)) (t : Tie U V 2 5 1 3 2)
    (he : P-T^2 = x K^3*W) :
    (initialCol U 3 2 (2*1)).coeff 0 = (border W).eval z := by
  obtain ⟨φ,hp',_,hx,hb'⟩ := path.transport
  have he' : U-φ (center z T)^2 = x K^3*φ (center z W) := by
    have h := congrArg φ (congrArg (center z) he)
    rw [map_sub,map_pow,map_mul,map_pow,show center z (x K) = x K by simp [center],
      map_sub,hp',map_pow,map_mul,map_pow,hx] at h
    exact h
  obtain ⟨p,_,hg',_,hb⟩ := terminal_rows (n := 2) (m := 1) hp
    t.first (by decide) (by decide) t.ap t.bp t.coprime (by decide) he'
  have h₀ := hg' 0 (by decide) (by decide)
  have hh := hb 0 (by decide)
  rw [coeff_zero_eq_eval_zero (p^2),eval_pow,← coeff_zero_eq_eval_zero,h₀,zero_pow (by decide),
    sub_zero,hb',border_center,coeff_zero_eq_eval_zero ((border W).comp (X+C z)),
    eval_comp,eval_add,eval_X,eval_C,zero_add] at hh
  exact hh

theorem simple (h : Chart (center z P) (center z Q) 2 5 2 5 1)
    (hp : border P = f^2) (hq : border Q = f^5)
    (hj : localJac (↑(2*2:ℕ)) (↑(5*2:ℕ)) P Q = MvPolynomial.C J*x K^((2+5)*2-5))
    (hz : f.rootMultiplicity z = 1) (hw : P-T^2 = x K^3*W) :
    15*((border W).eval z)^3*(derivative f).eval z = 8*J := by
  obtain ⟨U,V,path,h',t⟩ := single h
  have hj' : localJac (↑(2*2:ℕ)) (↑(5*2:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((2+5)*2-5) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 2) (d := 1) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have h₀ := endpoint (f := initialCol U 3 2 (2*1)) (g := initialCol V 3 2 (5*1)) ha
    (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (u := 2*J) (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using he)
  obtain ⟨ha',hn⟩ := TwoHundred.simple_top (P := P) (r := 2) (α := 1) (by simpa using hp) hz
  have hb' := (TwoHundred.simple_top (P := Q) (r := 5) (α := 1) (by simpa using hq) hz).1
  change (border (center z P)).coeff (2*1) = _ at ha'
  change (border (center z Q)).coeff (5*1) = _ at hb'
  change 8*(initialCol U 3 2 (2*1)).coeff (2*1)^2*(2*J) =
    30*(initialCol U 3 2 (2*1)).coeff 0^3*(initialCol V 3 2 (5*1)).coeff (5*1) at h₀
  rw [constant path h'.first t hw,t.first.initial_top t.bp,t.second.initial_top t.bp,
    path.border_eq.1,path.border_eq.2,ha',hb'] at h₀
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  linear_combination -h₀/2

end J2.Fourteen360
