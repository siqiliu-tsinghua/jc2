module

public import J2.TwoForty.Triple.Quiet
public import J2.Coefficients.Cone

/-! # Dividing the two polynomial parts at depths 23 and 46 -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q G R S E F L W : Plane K}
    {a J c d e z α β t : K} {f : Polynomial K} {m n : ℕ}

abbrev slope (j : ℤ) := dir (-1) j

theorem view_bound (P : Plane K) (z α β : K) : Bound (slope 7) (view z α β P) 0 := by
  have hx : Bound (slope 7) (x K) (-1) := bound_x _ _
  have hy : Bound (slope 7) (y K) 7 := bound_y _ _
  have hu : Bound (slope 7) (view z α β (x K)) 0 := by
    rw [view_x]
    exact (hx.pow 2).mono (by decide)
  have hv : Bound (slope 7) (view z α β (y K)) 0 := by
    rw [view_y]
    have ht : Bound (slope 7) (C z+C α*x K^2+C β*x K^4+x K^5*y K) 2 :=
      ((((bound_C _ z).mono (by decide)).add (((hx.pow 2).C_mul _).mono (by decide))).add
        (((hx.pow 4).C_mul _).mono (by decide))).add (((hx.pow 5).mul hy).mono (by decide))
    exact ((hx.pow 2).mul ht).mono (by decide)
  rw [P.as_sum,map_sum]
  apply bound_sum
  intro w _
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,view_C]
  exact (((hu.pow _).mul (hv.pow _)).C_mul _).mono (by simp)

theorem view_error (h : x K^m ∣ W) (z α β : K) :
    Bound (slope 7) (view z α β W) (-(2*(m:ℤ))) := by
  obtain ⟨W,rfl⟩ := h
  rw [map_mul,map_pow,view_x,← pow_mul]
  exact (((bound_x _ _).pow _).mul (view_bound _ _ _ _)).mono (by simp [slope])

theorem Fractions.centered (h : Fractions P Q G R S c d e) (a : K) :
    Fractions (center a P) (center a Q) (center a G) (center a R) (center a S) c d e := by
  refine ⟨h.first.subst (bound_x _ _) (bound_center (by decide) _),
    h.second.subst (bound_x _ _) (bound_center (by decide) _),?_,?_⟩
  · simpa only [center,map_pow,map_mul,map_add,map_sub,subst_C,subst_x] using
      map_dvd (center a) h.linear
  simpa only [center,map_pow,map_mul,map_add,map_sub,subst_C,subst_x] using
    map_dvd (center a) h.square

structure Scaled (E F L R S : Plane K) (c d e : K) : Prop where
  linear : Bound (slope 7) (L*F-E*(L*R+C c)) 51
  square : Bound (slope 7) (L*(L*F^2)-E^2*(L*(L*S+C d*x K)+C e)) 126

theorem Fractions.clear (h : Fractions P Q G R S c d e)
    (hP : view z α β P = x K^69*E) (hQ : view z α β Q = x K^92*F)
    (hG : view z α β G = x K^7*L) (he : (border E).natDegree = 9)
    (hl : (border L).natDegree = 1) :
    ∃ U V, view z α β R = x K^23*U ∧ view z α β S = x K^46*V ∧ Scaled E F L U V c d e := by
  have he' : border E ≠ 0 := fun h => by simp [h] at he
  have hl' : border L ≠ 0 := fun h => by simp [h] at hl
  have ht := view_error h.linear z α β
  have hw := view_error h.square z α β
  simp only [map_mul,map_add,map_sub,map_pow,view_x,view_C,hP,hQ,hG] at ht hw
  rw [show x K^7*L*(x K^92*F)-x K^69*E*(x K^7*L*view z α β R+C c*(x K^2)^15) =
      x K^76*(x K^23*(L*F-E*C c)-E*L*view z α β R) by ring] at ht
  have h₁ : Bound (dir (-1) 7) (x K^23*(L*F-E*C c)-E*L*view z α β R) 28 :=
    ht.unpad_dir.mono (by decide)
  obtain ⟨U,hu,hU⟩ := h₁.clear_factor (by decide)
    (by rw [map_mul];exact mul_ne_zero he' hl')
    (by rw [map_mul,Polynomial.natDegree_mul he' hl',he,hl];decide)
  rw [show x K^7*L*(x K^7*L*(x K^92*F)^2)-
      (x K^69*E)^2*(x K^7*L*(x K^7*L*view z α β S+C d*(x K^2)^27)+C e*(x K^2)^30) =
      x K^152*(x K^46*(L*(L*F^2)-E^2*(L*(C d*x K)+C e))-E^2*L^2*view z α β S) by ring] at hw
  have h₂ : Bound (dir (-1) 7)
      (x K^46*(L*(L*F^2)-E^2*(L*(C d*x K)+C e))-E^2*L^2*view z α β S) 80 :=
    hw.unpad_dir.mono (by decide)
  obtain ⟨V,hv,hV⟩ := h₂.clear_factor (by decide)
    (by rw [map_mul,map_pow,map_pow];exact mul_ne_zero (pow_ne_zero _ he') (pow_ne_zero _ hl'))
    (by rw [map_mul,map_pow,map_pow,Polynomial.natDegree_mul (pow_ne_zero _ he')
      (pow_ne_zero _ hl'),Polynomial.natDegree_pow,Polynomial.natDegree_pow,he,hl];decide)
  refine ⟨U,V,hu,hv,?_,?_⟩
  · rw [show L*F-E*(L*U+C c) = L*F-E*C c-E*L*U by ring]
    exact hU
  rw [show L*(L*F^2)-E^2*(L*(L*V+C d*x K)+C e) =
    L*(L*F^2)-E^2*(L*(C d*x K)+C e)-E^2*L^2*V by ring]
  exact hV

open Polynomial in
theorem Point.parts (h : Point P Q J f z α β) (hf : Fractions P Q G R S c d e)
    (hg : view z α β G = x K^7*L) (hn : t ≠ 0) (hl : border L = Polynomial.C t*Polynomial.X) :
    ∃ U V, view z α β R = x K^23*U ∧ view z α β S = x K^46*V ∧
      Scaled (corner z α β 12 9 P) (corner z α β 16 12 Q) L U V c d e := by
  obtain ⟨u,g⟩ := h.form
  exact hf.clear h.expand_left h.expand_right hg g.da
    (by rw [hl,natDegree_C_mul hn,natDegree_X])

end J2.TwoForty.First
