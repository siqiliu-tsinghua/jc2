module

public import J2.SevenTen.Mother
public import J2.SevenTen.Input
public import J2.GD.Jet.Agree

/-! # Normalized angle, two truncated rational powers and the six selected entries -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {P Q R A B : Plane K} {m l i j n t r s : ℕ}
variable {f g e b d w a₀ a₁ a₂ b₀ b₁ b₂ : K[X]} {J u : K}

/-- The normalized polynomial data entering the two variational equations. -/
structure Angle (f g e b d w : K[X]) (J : K) : Prop extends Area f g e b d w J where
  jn : J ≠ 0
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = 7
  dg : g.natDegree = 10
  de : e.natDegree ≤ 22
  db : b.natDegree ≤ 25
  dd : d.natDegree ≤ 38
  dw : w.natDegree ≤ 41
  ve : X^16 ∣ e
  vb : X^16 ∣ b
  vd : X^31 ∣ d
  vw : X^31 ∣ w
  slope : d.coeff 31 ≠ 0

/-- The two rational powers obey B=Q/P and A=B³/P. Powers of the original
vertical variable have already been included in the choice of indices. -/
structure Ratios (f g e b d w a₀ a₁ a₂ b₀ b₁ b₂ : K[X]) : Prop where
  b0 : Agree 5 g (f*b₀)
  b1 : Agree 20 b (f*b₁+e*b₀)
  b2 : Agree 36 w (f*b₂+e*b₁+d*b₀)
  a0 : Agree 3 (b₀^3) (f*a₀)
  a1 : Agree 19 (3*b₀^2*b₁) (f*a₁+e*a₀)
  a2 : Agree 34 (3*b₀^2*b₂+3*b₀*b₁^2) (f*a₂+e*a₁+d*a₀)

def Either (a₀ a₁ a₂ b₀ b₁ b₂ : K[X]) :=
  b₀.coeff 3 = 0 ∨ (a₂.coeff 33 = 0 ∧
    (a₁.coeff 18 = 0 ∨ a₀.coeff 2*b₂.coeff 35 = a₁.coeff 18*b₁.coeff 19))

theorem cube (s : Rows P Q A B) (hp : border P ≠ 0) :
    x K^6 ∣ B^3-y K^17*(P*A) := by
  have hd := (pow_dvd_pow (x K) (show 6 ≤ 9 by decide)).trans s.divB
  have he := dvd_mul_of_dvd_left hd
    ((y K^8*Q)^2+(y K^8*Q)*(P*B)+(P*B)^2)
  have hg := dvd_mul_of_dvd_left s.divA (y K^17)
  apply x_pow_cancel (P := P^3) (by rw [map_pow]; exact pow_ne_zero _ hp)
  convert dvd_sub hg he using 1
  ring

theorem cube_rows (h : Fits B m) :
    line (3*m) 0 (B^3) = line m 0 B^3 ∧
    line (3*m) 1 (B^3) = 3*line m 0 B^2*line m 1 B ∧
    line (3*m) 2 (B^3) = 3*line m 0 B^2*line m 2 B+3*line m 0 B*line m 1 B^2 := by
  rw [show 3*m = m+m+m by omega,show B^3 = B*B*B by ring,
    (h.prod h).row0 h,(h.prod h).row1 h,(h.prod h).row2 h,h.row0 h,h.row1 h,h.row2 h]
  constructor
  · ring
  constructor <;> ring

theorem Fits.pad (h : Fits P m) (l : ℕ) (t : ℕ) :
    line (l+m) t (y K^l*P) = line m t P := by
  rw [(fits_y l).lines h]
  simp [line_y,ite_mul,Finset.sum_ite_eq]

theorem scaled (h : Agree n f g) (u : K) : Agree n (C u*f) (C u*g) :=
  (Agree.refl _).mul h

theorem ratios (s : Rows P Q A B) (h : Fits P 50) (g : Fits Q 70) (hp : border P ≠ 0)
    (u : K) :
    Ratios (C (u^5)*line 50 0 P) (C (u^7)*line 70 0 Q)
      (C (u^5)*line 50 1 P) (C (u^7)*line 70 1 Q)
      (C (u^5)*line 50 2 P) (C (u^7)*line 70 2 Q)
      (C u*line 17 0 A) (C u*line 17 1 A) (C u*line 17 2 A)
      (C (u^2)*line 28 0 B) (C (u^2)*line 28 1 B) (C (u^2)*line 28 2 B) := by
  have ha : Fits A 17 := s.wa
  have hb : Fits B 28 := s.wb
  have hd (r t : ℕ) := ((fits_y 8).prod g).equal (r := r) (t := t) (h.prod hb) s.divB
  have he (r t : ℕ) := (hb.power 3).equal (r := r) (t := t) ((fits_y 17).prod (h.prod ha)) (cube s hp)
  obtain ⟨h₀,h₁,h₂⟩ := cube_rows hb
  constructor
  · have hh := scaled (show Agree 5 _ _ from hd (r := 5) (t := 0) (by decide)) (u^7)
    rw [g.pad,h.row0 hb] at hh
    convert hh using 1
    simp only [map_pow]
    ring
  · have hh := scaled (show Agree 20 _ _ from hd (r := 20) (t := 1) (by decide)) (u^7)
    rw [g.pad,h.row1 hb] at hh
    convert hh using 1
    simp only [map_pow]
    ring
  · have hh := scaled (show Agree 36 _ _ from hd (r := 36) (t := 2) (by decide)) (u^7)
    rw [g.pad,h.row2 hb] at hh
    convert hh using 1
    simp only [map_pow]
    ring
  · have hh := scaled (show Agree 3 _ _ from he (r := 3) (t := 0) (by decide)) (u^6)
    rw [h₀,(h.prod ha).pad,h.row0 ha] at hh
    convert hh using 1 <;> simp only [map_pow] <;> ring
  · have hh := scaled (show Agree 19 _ _ from he (r := 19) (t := 1) (by decide)) (u^6)
    rw [h₁,(h.prod ha).pad,h.row1 ha] at hh
    convert hh using 1 <;> simp only [map_pow] <;> ring
  · have hh := scaled (show Agree 34 _ _ from he (r := 34) (t := 2) (by decide)) (u^6)
    rw [h₂,(h.prod ha).pad,h.row2 ha] at hh
    convert hh using 1 <;> simp only [map_pow] <;> ring

theorem alternatives (s : Rows P Q A B) (r : Required A B) (u : K) :
    Either (C u*line 17 0 A) (C u*line 17 1 A) (C u*line 17 2 A)
      (C (u^2)*line 28 0 B) (C (u^2)*line 28 1 B) (C (u^2)*line 28 2 B) := by
  have ha : Fits A 17 := s.wa
  have hb : Fits B 28 := s.wb
  unfold Either
  simp only [coeff_C_mul]
  rw [ha.read (i := 4) (j := 3) (t := 0) (n := 2) rfl rfl,
    ha.read (i := 5) (j := 0) (t := 1) (n := 18) rfl rfl,
    ha.read (i := 4) (j := 4) (t := 2) (n := 33) rfl rfl,
    hb.read (i := 6) (j := 7) (t := 0) (n := 3) rfl rfl,
    hb.read (i := 7) (j := 4) (t := 1) (n := 19) rfl rfl,
    hb.read (i := 8) (j := 1) (t := 2) (n := 35) rfl rfl]
  rcases r with h|⟨h,r⟩
  · exact .inl (by rw [h,mul_zero])
  refine .inr ⟨by rw [h,mul_zero],?_⟩
  rcases r with h'|h'
  · exact .inl (by rw [h',mul_zero])
  right
  linear_combination u^3*h'

theorem angle [CharZero K] (h : Fits P 50) (g : Fits Q 70)
    (he : localJac 15 21 P Q = MvPolynomial.C J*x K^34) (hj : J ≠ 0) {q : K}
    (hu : u*q = 1) (hp : entry P 0 50 = q^5) (hq : entry Q 0 70 = q^7)
    (hd : entry P 0 51 ≠ 0) :
    Angle (C (u^5)*line 50 0 P) (C (u^7)*line 70 0 Q)
      (C (u^5)*line 50 1 P) (C (u^7)*line 70 1 Q)
      (C (u^5)*line 50 2 P) (C (u^7)*line 70 2 Q) (u^5*u^7*J) := by
  have hn : u ≠ 0 := left_ne_zero_of_mul (hu.trans_ne one_ne_zero)
  have hn' := mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hn) (pow_ne_zero 7 hn)) hj
  have hv := area h g he (u^5) (u^7)
  have hg := GD.theta_le 7 5 (C (u^5)*line 50 0 P) (C (u^7)*line 70 0 Q)
  rw [hv.head,natDegree_C_mul hn',natDegree_X_pow,
    natDegree_C_mul (pow_ne_zero _ hn),natDegree_C_mul (pow_ne_zero _ hn)] at hg
  have h₀ : (line 50 0 P).natDegree ≤ 7 := h.degree 0
  have h₁ : (line 70 0 Q).natDegree ≤ 10 := g.degree 0
  refine ⟨hv,hn',?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [coeff_C_mul,h.read (i := 0) (j := 50) rfl rfl,hp,← mul_pow,hu,one_pow]
  · rw [coeff_C_mul,g.read (i := 0) (j := 70) rfl rfl,hq,← mul_pow,hu,one_pow]
  · rw [natDegree_C_mul (pow_ne_zero _ hn)]; omega
  · rw [natDegree_C_mul (pow_ne_zero _ hn)]; omega
  · rw [natDegree_C_mul (pow_ne_zero _ hn)]; exact h.degree 1
  · rw [natDegree_C_mul (pow_ne_zero _ hn)]; exact g.degree 1
  · rw [natDegree_C_mul (pow_ne_zero _ hn)]; exact h.degree 2
  · rw [natDegree_C_mul (pow_ne_zero _ hn)]; exact g.degree 2
  · exact dvd_mul_of_dvd_right (h.dvd (by decide)) _
  · exact dvd_mul_of_dvd_right (g.dvd (by decide)) _
  · exact dvd_mul_of_dvd_right (h.dvd (by decide)) _
  · exact dvd_mul_of_dvd_right (g.dvd (by decide)) _
  rw [coeff_C_mul,h.read (i := 0) (j := 51) rfl rfl]
  exact mul_ne_zero (pow_ne_zero _ hn) hd

theorem normalize [CharZero K] [IsAlgClosed K] {γ : ℕ} (h : Frame P Q R f J γ)
    (s : Rows P Q A B) (r : Required A B) :
    ∃ (p q e b d w a₀ a₁ a₂ b₀ b₁ b₂ : K[X]) (j : K), Angle p q e b d w j ∧
      Ratios p q e b d w a₀ a₁ a₂ b₀ b₁ b₂ ∧ Either a₀ a₁ a₂ b₀ b₁ b₂ := by
  obtain ⟨v,hv,hp,hq,hd⟩ := mother h
  have h₁ : Fits P 50 := h.tie.first
  have h₂ : Fits Q 70 := h.tie.second
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,
    angle h₁ h₂ h.equation h.jn (inv_mul_cancel₀ hv) hp hq hd,
    ratios s h₁ h₂ (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero) _,
    alternatives s r _⟩

end J2.SevenTen.Grid
