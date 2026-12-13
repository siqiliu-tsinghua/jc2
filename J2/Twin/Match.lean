module

public import J2.Twin.Choose

/-!
# One correction and two compatible ninth coefficients

Resonance on the parent bounds how far below row 51 a monomial
could lie. After passing to the opposite column, the same bound
forces the correction to work there as well.
-/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Residue Poles
variable {K : Type*} [Field K] {P Q U V T R : Plane K} {f g : Polynomial K}
    {J α : K} {c : Correction K}

open Polynomial in
theorem flip_ninth [CharZero K] (h : RowRel 20 18 (base K^2) f) :
    (f.comp (Polynomial.X+Polynomial.C (-1))).coeff 9 = -(f.coeff 9) := by
  let W : Polynomial K := Polynomial.X*(Polynomial.X+1)
  have hn : W ≠ 0 := mul_ne_zero X_ne_zero (by simpa using (monic_X_add_C (1:K)).ne_zero)
  have hb : base K^2 = W^10 := by unfold W base; ring
  rw [hb] at h
  by_cases hz : f = 0
  · simp [hz]
  have hr : RowRel 20 2 (W^10) W := by
    unfold RowRel
    rw [derivative_pow]
    norm_num [map_ofNat]; ring
  obtain ⟨a,_,ha⟩ := h.unique (hr.pow 9) (by decide) (pow_ne_zero _ hn) hz (pow_ne_zero _ hn)
  have hc : W.comp (Polynomial.X+Polynomial.C (-1)) = Polynomial.X*(Polynomial.X-1) := by
    simp [W,sub_eq_add_neg,mul_comm]
  have he (t : K) : ((Polynomial.X*(Polynomial.X+Polynomial.C t))^9).coeff 9 = t^9 := by
    have hh := coeff_X_pow_mul ((Polynomial.X+Polynomial.C t)^9) 9 0
    rw [mul_pow,← show 0+9 = 9 from rfl,hh,coeff_zero_eq_eval_zero]
    simp
  rw [ha,mul_comp,C_comp,pow_comp,hc,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  have hp := he 1
  have hq := he (-1)
  rw [map_one,one_pow] at hp
  rw [map_neg,map_one,← sub_eq_add_neg] at hq
  unfold W
  rw [hp,hq]; ring

theorem Correction.inside (h : Correction K) (hp : Bound (inward 1 1) P (-10))
    (hq : Bound (inward 1 1) Q (-15)) (he : h.value 10 P Q = x K^42*R) :
    h.value 5 (inner 10 P) (inner 15 Q) = x K^12*Residue.zoom 1 1 R ∧
    (coeffX (h.value 5 (inner 10 P) (inner 15 Q)) 21).coeff 9 = (border R).coeff 9 := by
  have hx : Residue.zoom 1 1 (x K) = x K := by simp [Residue.zoom]
  have hh := h.zoom hp hq
  rw [he,map_mul,map_pow,hx,show x K^42 = x K^30*x K^12 by rw [← pow_add],mul_assoc] at hh
  have ht := (mul_left_cancel₀ (pow_ne_zero 30 (X_ne_zero 0 : x K ≠ 0)) hh).symm
  refine ⟨ht,?_⟩
  rw [ht,show 21 = 12+9 from rfl,coeffX_pad,zoom_diagonal]

variable [CharZero K]

theorem Front.outside (h : Front P Q f J)
    (hv : x K^21 ∣ c.value 5 (inner 10 P) (inner 15 Q)) :
    ∃ R, c.value 10 P Q = x K^42*R ∧ RowRel 20 18 (base K^2) (border R) := by
  have hx : x K^51 ∣ zoom 1 1 (c.value 10 P Q) := by
    rw [c.zoom h.lowP h.lowQ,show 51 = 30+21 from rfl,pow_add]
    exact mul_dvd_mul_left _ hv
  have hh : x K^45 ∣ localJac 20 60 P (c.value 10 P Q) := ⟨_,c.equation (n := 10) h.eqn⟩
  have ht : x K^42 ∣ c.value 10 P Q := by
    apply dvd_raise (m := 0) (by simp) (by decide)
    intro i _ hi hd hn
    have hr := (localJac_relation hd hh (by omega)).orders (by decide) h.chart.first.ne hn
      (by rw [h.degree]; decide) 0
    rw [h.ord] at hr
    have := zoom_order hn hx
    omega
  have he := localJac_relation ht hh (by decide)
  obtain ⟨R,hr⟩ := ht
  rw [hr,coeffX_of_pad,h.first] at he
  exact ⟨R,hr,he⟩

theorem forced_order (hp : border P = g^2) (hd : g.natDegree = 5)
    (hj : localJac 10 15 P Q = C J*x K^21)
    (he : c.value 5 P Q = x K^12*zoom 1 1 R) : x K^21 ∣ c.value 5 P Q := by
  have hh : x K^21 ∣ localJac 10 30 P (c.value 5 P Q) := ⟨_,c.equation (n := 5) hj⟩
  have hd' : (border P).natDegree = 10 := by rw [hp,Polynomial.natDegree_pow,hd]
  have hp' : border P ≠ 0 := fun hz => by rw [hz,Polynomial.natDegree_zero] at hd'; contradiction
  apply dvd_raise (show x K^12 ∣ _ from ⟨_,he⟩) (by decide)
  intro i hi hi' hv hn
  have hr := (localJac_relation hv hh hi').degrees (by decide) hp' hn (by omega)
  rw [hd',he,← Nat.add_sub_of_le hi,coeffX_pad] at hr
  have := zoom_degree R (i-12)
  omega

open Polynomial in
def Row (f W : Polynomial K) (J : K) :=
  5*f*derivative W - 9*derivative f*W = Polynomial.C J*f^2

open Polynomial in
theorem identify (hp : border P = f^2) (hf : f ≠ 0)
    (hj : localJac 10 15 P Q = MvPolynomial.C J*x K^21)
    (hq : J2.border Q = Polynomial.C α*f^3)
    (hv : x K^21 ∣ c.value 5 P Q) :
    Row f (coeffX (c.value 5 P Q) 21) (J*α) := by
  have hh : localJac 10 30 P (c.value 5 P Q) = x K^21*(MvPolynomial.C J*c.slope 5 P Q) :=
    c.equation (n := 5) hj
  have he := congrArg (fun d => coeffX d 21) hh
  simp only [localJac_row _ _ _ hv,coeffX_of_pad,hp,Correction.slope,map_sub,map_mul,
    map_pow,border_C,border_x,hq,derivative_pow] at he
  norm_num [map_ofNat] at he
  unfold Row
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:Polynomial K) ≠ 0) hf)
  rw [map_mul]
  linear_combination he

theorem Front.matching (h : Front P Q f J) (u : Away P Q U V T g α J 1 1 5 4 3) :
    ∃ A B, Row f A J ∧ Row g B (-J) ∧ B.coeff 9 = -(A.coeff 9) := by
  obtain ⟨c,hc⟩ := h.side.choose h.zero
  obtain ⟨R,hR,hr⟩ := h.outside hc
  have h₀ := (c.inside h.lowP h.lowQ hR).2
  have hv : c.value 10 (center (-1) P) (center (-1) Q) = x K^42*center (-1) R := by
    rw [center,c.move,hR,map_mul,map_pow,subst_x]
  obtain ⟨S,hS,hs⟩ := c.path u.path hv
  obtain ⟨he,h₁⟩ := c.inside u.hp u.hq hS
  have hj : localJac 10 15 (inner 10 U) (inner 15 V) = C J*x K^21 := by
    have ht : localJac 20 30 (center (-1) P) (center (-1) Q) = C J*x K^45 := by
      rw [center,localJac_subst_y,h.eqn]; simp [y]
    have hx := inward_source (a := 1) (b := 1) (R := -10) (S := -15)
      u.hp u.hq (u.path.keep ht)
    simpa [inner] using hx
  have hh := forced_order (P := inner 10 U) u.side.first u.side.degree hj he
  have hb : border (inner 15 V) = Polynomial.C (-1)*g^3 := by
    have hx := u.side.second
    rw [map_neg] at hx
    rw [map_neg,map_one,neg_mul,one_mul]
    exact neg_eq_iff_eq_neg.mp hx
  have ha := identify h.innerP h.monic.ne_zero h.innerEq
    (α := 1) (by rw [map_one,one_mul,h.innerQ]) hc
  have hf := identify u.side.first u.side.monic.ne_zero hj hb hh
  rw [mul_one] at ha
  rw [mul_neg,mul_one] at hf
  rw [hs,border_center,flip_ninth hr] at h₁
  exact ⟨_,_,ha,hf,h₁.trans (congrArg Neg.neg h₀.symm)⟩

end J2.Twin
