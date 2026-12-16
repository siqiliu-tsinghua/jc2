module

public import J2.ThreeEleven.Pair
public import J2.Sixfold.Shift
public import J2.NineBranches.Seven
public import J2.Residue.Linear

/-! # The quadratic test at a sevenfold point of the 7 to 2 crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeEleven.Seven
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R H : Plane K} {a z J : K} {f : K[X]}

/-- The quadratic test has leading term 2aY in the chart of depth 8/3. -/
def test (a b : K) : Plane K :=
  MvPolynomial.C (2*a)*y K + (y K+MvPolynomial.C b*x K^2)^2

open MvPolynomial in
theorem leading (a b : K) :
    Bound (inward 8 3) (test a b) (-((8:ℤ)*↑(1:ℕ))) ∧
    initialCol (test a b) 8 3 1 = Polynomial.C (2*a)*Polynomial.X := by
  have hy := (bound_y K (inward 8 3)).C_mul (2*a)
  have hb : Bound (inward 8 3) (y K+MvPolynomial.C b*x K^2) (-6) :=
    ((bound_y _ _).mono (by decide)).add (((bound_x _ _).pow 2).C_mul _)
  have h : Bound (inward 8 3) (test a b) (-((8:ℤ)*↑(1:ℕ))) := hy.add ((hb.pow 2).mono (by decide))
  refine ⟨h,?_⟩
  change border (reindex (inward 8 3) (-((8:ℤ)*↑(1:ℕ))) 1 (test a b)) = _
  rw [h.border_reindex,test,map_add,(hb.pow 2).face_zero (by decide),add_zero]
  rw [face_C_mul,map_mul,col_C]
  exact congrArg (Polynomial.C (2*a)*·) (face_y K (inward 8 3))

open MvPolynomial OneForty in
theorem shift_test (h₀ : Value P Q 21 192 22 0)
    (h₁ : Value P ((y K+MvPolynomial.C a)*Q) 21 192 23 0)
    (h₂ : Value P ((y K+MvPolynomial.C a)^2*Q) 21 192 24 0)
    (h₃ : Value P Q 21 192 24 0) (t b : K) :
    Value (near 0 t b P) (test a b*near 0 t b Q) 21 192 24 0 := by
  have hh := ((h₂.add (h₁.pad (-2*t) 1)).add (h₀.pad (t^2-2*a*b) 2)).add (h₃.pad (-a^2) 0)
  have hn : ∀ W : Plane K, subst (x K) (shiftY 2 b) (subst (x K) (shiftY 1 t) W) =
      near 0 t b W := by
    intro W
    simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_zero]
    congr 2
    ring
  have hv := (hh.shift (by decide) (by decide : 0 < 1) t).shift (by decide) (by decide : 0 < 2) b
  rw [hn,hn] at hv
  simp only [mul_zero,add_zero] at hv
  convert hv using 1
  simp only [test,near,map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,subst_C,subst_x,subst_y,
    map_zero]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem terminal (h : Data 3 4 19 5 19 9 P Q R f J) (s : Pair f a)
    (hp : Cover.Character 7 2 57 P) (hq : Cover.Character 7 2 76 Q) : False := by
  have h₀ := isolate h s hp hq (j := 0) (i := 22) (by decide) (by decide) (by decide) (by decide)
  have h₁ := isolate h s hp hq (j := 1) (i := 23) (by decide) (by decide) (by decide) (by decide)
  have h₂ := isolate h s hp hq (j := 2) (i := 24) (by decide) (by decide) (by decide) (by decide)
  have h₃ := isolate h s hp hq (j := 0) (i := 24) (by decide) (by decide) (by decide) (by decide)
  rw [pow_zero,one_mul] at h₀ h₃
  rw [pow_one,map_mul,show center a (y K) = y K+MvPolynomial.C a by simp [center]] at h₁
  rw [map_mul,map_pow,show center a (y K) = y K+MvPolynomial.C a by simp [center]] at h₂
  have ht := s.heavy a rfl
  obtain ⟨U,V,path,g,t⟩ := (h.chart ht (by decide)).forced
    (a := 8) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨c,d,rfl,rfl⟩ := Sixfold.quadratic path t (by decide)
  have hv := shift_test h₀ h₁ h₂ h₃ c d
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero a
  rw [ht] at hF
  have form := t.endForm g path h.first h.second (h.centered a) hF (d := 1) rfl (by decide) rfl
  obtain ⟨hg,hg'⟩ := leading a d
  obtain ⟨hb,hb'⟩ := hg.initial_mul t.second
  obtain ⟨T,hT,hr,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first hb rfl (by decide) form.da
  have hn : 2*a ≠ 0 := mul_ne_zero (by norm_num) s.nz
  rw [hb',hg',mul_assoc] at hdiv
  refine NineBranches.seven_pole form (by norm_num [h.jn]) (W := T*C (2*a)⁻¹)
    (by rw [degree_mul_C (inv_ne_zero hn)]; exact hT)
    (by rw [coeff_mul_C,hr,zero_mul,zero_mul]) ?_
  convert dvd_mul_of_dvd_left hdiv (C (2*a)⁻¹) using 1
  rw [sub_mul,mul_right_comm,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]

theorem exclude (h : Branch P Q H z 76 3 4 57 19 7 2 19 5 7) : False := by
  obtain ⟨_,_,_,_,d,hp,hq⟩ := Cover.full h (γ := 9) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,he⟩ := Cover.positive_zero h
  refine terminal d ⟨ha,h₀,ho,?_⟩ hp hq
  intro w hw
  by_cases hn : w = 0
  · subst w; omega
  have := hl w hn hw
  omega

end J2.ThreeEleven.Seven
