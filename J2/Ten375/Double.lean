module

public import J2.Ten375.Split
public import J2.Poles.DoubleTerminal
public import J2.Cover.Recover

/-! # The quadratic test at index 33 sees a nonzero double residue -/

@[expose] public section
noncomputable section
namespace J2.Ten375
open Polynomial Residue Poles
open scoped Classical

open Cluster MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

private theorem terminalDouble (h : Chart (center z P) (center z Q) 2 3 15 9 2)
    (hz : z ≠ 0) (hv : Vanishes (center z P) (center z (y K^2*Q)) 4 128 22) : False := by
  obtain ⟨U,V,path,g,t⟩ := h.forced (a := 22) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨u,T,hw⟩ := path.carry
  have ha : (initialCol U 22 3 4).natDegree = 4 := g.first.column_degree t.ap t.bp t.first
  have hb : (initialCol V 22 3 6).natDegree = 6 := g.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hJ,hj⟩ := g.equation
  have hx := t.end_eqn hj (d := 1) rfl (by decide) rfl
  obtain ⟨A,hA,he,hdiv⟩ := hw.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (W := test 22 3 z u (zoom 22 3 T) (y K^2)) (by simp)
    (by decide) (by decide) ha
  have he' : border (test 22 3 z u (zoom 22 3 T) (y K^2)) = C (z^2) := by simp [test]
  rw [he'] at hdiv
  apply double_nonzero ha (by rw [natDegree_C_mul (pow_ne_zero 2 hz),hb])
    (fun _ => t.first.initial_gap t.coprime) _ _ _ hA hdiv (he.trans (zero_mul _))
    (J := z^2*(↑(3:ℕ)*J/↑(1:ℕ)))
  · intro j hj hn
    rw [coeff_C_mul,t.second.initial_gap t.coprime hj hn,mul_zero]
  · rw [derivative_C_mul,map_mul]
    linear_combination C (z^2)*hx
  exact mul_ne_zero (pow_ne_zero 2 hz) (div_ne_zero (mul_ne_zero (by norm_num) hJ) (by norm_num))

theorem Opening.nonzero (h : Opening P Q H) (hv : Value P (y K^2*Q) 20 512 33 0) : False := by
  have t := h.tie
  obtain ⟨a,b,J,ha,_,g⟩ := normalized_child h.base t h.cut h.split
  obtain ⟨L,ho,hl⟩ := h.orbit
  have hp := (t.first.focus_character (u := 4) t.bp (by decide) (by decide)).scale a
  have hq := ((t.second.focus_character (u := 4) t.bp (by decide) (by decide)).scale b).weight t.bp 2
  rw [← pow_one Q] at hv
  have hw := (hv.weighted_child (j := 22) (M := 128) (by decide) t.ap t.bp
    t.first t.second (by decide) (by decide)).normalize_child ha b
  rw [pow_one] at hw
  obtain ⟨z,hz,hk,hu⟩ := hw.recover_one g.first g.monic g.degree (by decide)
    (by decide) (by decide) hp hq (a := 4) (by decide) (by decide) ho hl
  exact terminalDouble (g.chart hk (by decide)) hz hu

end J2.Ten375
