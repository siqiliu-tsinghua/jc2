module

public import J2.ThreeEightyFour.Ratio
public import J2.Poles.Triple
public import J2.Poles.Face

/-! # The ratio at each of the two possible triple centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V W T R : Plane K} {f g L A B S : K[X]} {u v w t J z a b c d p q : K}

open GD TwoForty.First

def Law (J u v : K) : Prop := ∃ j : K, spectrum j = 0 ∧ 2*J = 5*u^2*v^5*j

omit [IsAlgClosed K] in
theorem Law.ne (h : Law J u v) (hj : J ≠ 0) : v ≠ 0 := by
  obtain ⟨_,_,he⟩ := h
  intro hz
  rw [hz,zero_pow (by decide : 5 ≠ 0),mul_zero,zero_mul] at he
  exact mul_ne_zero (by norm_num) hj he

omit [CharZero K] [IsAlgClosed K] in
theorem at_zero (h : EndForm 3 4 3 2 A B u (2*J)) :
    -4*A.coeff 1*B.coeff 0 = 2*J := by
  have he := congrArg (fun p : K[X] => p.coeff 0) h.eqn
  have ha : A.coeff 0 = 0 := h.first _ (by decide) (by decide)
  norm_num [coeff_derivative,ha] at he
  linear_combination he

theorem angle (h : EndForm 3 4 3 2 A B u (2*J)) (hj : J ≠ 0)
    (hd : S.degree < 9) (hr : S.coeff 8 = v*A.coeff 9) (hs : A ∣ B-S) :
    Law J u v := by
  obtain ⟨f,g,m⟩ := h.compress (mul_ne_zero (by norm_num) hj)
    (by decide) (by decide) (by decide) (q := 10) rfl
  obtain ⟨x,y,z,d,hp,ht⟩ := TwoForty.First.data m
  obtain ⟨l,hl⟩ := jet_exists 1 4 (by decide : 0 < 3) m.jet.base
  have he := m.coefficient (j := 1) (p := 1) (w := 0) (d := 2) (v := v)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr)
    (by simpa using hs) (hl.lower (by decide))
  rw [pow_one,pow_one,(hp.cube hl).2.1] at he
  have hv : v = u*y := by
    apply mul_left_cancel₀ (pow_ne_zero 3 m.unit)
    linear_combination -he
  have hg := m.large.low
  obtain ⟨j,hj',h₁⟩ := normalize ht (eight hp m.jet (by omega))
  have hl := at_zero h
  have hA : A.coeff 1 = u^3*d :=
    (reflect_row m.small (i := 4) (by decide)).trans (by rw [hp.four])
  have hB : B.coeff 0 = u^4*g.coeff 6 := reflect_row m.large (i := 6) (by decide)
  rw [hA,hB] at hl
  refine ⟨j,hj',?_⟩
  rw [hv]
  linear_combination -hl-u^7*h₁

theorem triple (h : Face 3 4 8 6 8 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hf : f = (X-C z)^3*g) (hv : Value (center z P) (center z Q) 9 128 10 v) :
    Law J (g.eval z) v := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (a := 5) (b := 2)
    (by decide +kernel) (by decide) (by decide)
  have he := t.endForm h' path h.first h.second (n := 50) (h.centered z) hf
    (d := 1) rfl (by decide) rfl
  obtain ⟨T,hd,hr,hs⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) he.da
  exact angle (by simpa using he) h.jn hd hr hs

end J2.ThreeEightyFour.Half
