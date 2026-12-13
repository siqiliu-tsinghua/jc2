module

public import J2.TwoTen.Ten.LightFace
public import J2.Light.Pair

/-! # Paired light slopes for the 6 and 10 fold roots -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Residue Polynomial

namespace Light
variable {K : Type*} [Field K] {P Q W : Plane K} {a b : ℕ}

theorem late (hw : Wide (front Q 10 a b)) (ha : 0 < a) (hb : 0 < b)
    (ht : a*10 < b*30) (hs : Bound (inward 28 10) Q (-280)) : 2 < b := by
  by_contra! h
  have hab : 2*a ≤ 5*b := by omega
  apply hw.not_mono (i := 0) (j := 10)
  apply monoAt_of_unique hw.ne
  intro m hm
  have h₁ := inward_term hm
  have h₂ := inward_term_le ha hm
  have h₃ := hs _ (mem_face_iff.mp hm).1
  rw [wt_inward] at h₃
  have he : b*m 0 = a*(10-m 1) := by rw [Nat.mul_sub]; omega
  have h₄ : 2*m 0 ≤ 5*(10-m 1) := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [mul_left_comm,he,← Nat.mul_assoc,← Nat.mul_assoc, mul_comm b 5]
    exact Nat.mul_le_mul_right _ hab
  have he' : m 1 = 10 := by omega
  exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right,he'])

variable [CharZero K] [IsAlgClosed K]

theorem width (hp : Starts P 6) (hq : Starts Q 10) (ha : 0 < a) (hb : 0 < b)
    (ht : a*10 < b*30) (hc : a.Coprime b) (hw : Wide (front Q 10 a b))
    (hh : Bound (inward a b) Q (-((a:ℤ)*↑(10:ℕ))))
    (hj : localJac 30 18 Q P = x K^46*W) (hn : (border W).eval 0 ≠ 0) :
    b ≤ 2 := by
  have s : Split Q Q (front Q 10 a b) 1 1 10 a b := by
    refine ⟨hw.ne,homogeneous_face _ _ _,hw,hq.front_height ha b,1,1,one_ne_zero,one_ne_zero,?_⟩
    simp
  let f := col (front Q 10 a b)
  have hf : f ≠ 0 := s.col_ne hb
  have hd : f.natDegree = 10 := s.degree hb
  have h₀ : f.rootMultiplicity 0 < f.natDegree := by
    apply lt_of_le_of_ne (order_le_degree _ _)
    intro he
    obtain ⟨c,hn',he'⟩ := full_multiplicity hf hd (he.trans hd)
    rw [map_zero,sub_zero] at he'
    exact hw.not_mono (col_pure_mono s.hom hb hn' he')
  obtain ⟨z,hz,h₁,h₂⟩ := (s.column_gaps hc).order_at_zero hf h₀
  have hq' := layer_of_top (hq.top hh) (↑(30:ℕ))
  obtain ⟨A,g,hg⟩ := layer_exists (a:ℤ) b (↑(18:ℕ)) hp.nonzero
  have hl := hg.top.bound _ hp.mem
  rw [wt_inward,idx_left,idx_right] at hl
  have hA : 6*(3*(b:ℤ)-a) ≤ A := by omega
  have hB : 0 < 3*(b:ℤ)-a := by omega
  have hg' := hg.ne (by omega)
  have hg₀ : g.natDegree ≤ 6 := by
    obtain ⟨m,hm,hme⟩ := profile_hit (i := 1) (k := g.natDegree)
      (P := face (inward a b) (A-b*↑(18:ℕ)) P)
      (by rw [hg.row,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hg')
    have hh' := (mem_face_iff.mp hm).2
    rw [wt_inward,hme] at hh'
    apply Int.ofNat_le.mp
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr ha)
    have := mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg (m 0))
    omega
  have hrel : RowRel (10*(3*(b:ℤ)-a)) A f g := by
    have hL := GD.unit_layer (E := 30) (F := 18) (n := 46) ha hb hn hj
    have hr := hq'.rel hg hL (by omega)
    rwa [show 10*(3*(b:ℤ)-a) = b*↑(30:ℕ) + -((a:ℤ)*↑(10:ℕ)) by omega]
  have he := hrel.degrees (by omega) hf hg' (by omega)
  rw [hd] at he
  have hl' := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hg₀) hB.le
  have ha' : A = 6*(3*(b:ℤ)-a) := by
    have ht' : (3*(b:ℤ)-a)*g.natDegree = A := by
      push_cast at he
      apply mul_left_cancel₀ (by decide : (10:ℤ) ≠ 0)
      linear_combination he
    omega
  have ho := hrel.orders (by omega) hf hg' (by omega) z
  have heq : 5*(g.rootMultiplicity z:ℤ) = 3*(f.rootMultiplicity z:ℤ) := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hB.ne')
    rw [ha'] at ho
    linear_combination ho
  change 0 < f.rootMultiplicity z at h₁
  have hr := Nat.mul_le_mul_left b (show 5 ≤ f.rootMultiplicity z by omega)
  change f.rootMultiplicity 0+b*f.rootMultiplicity z ≤ f.natDegree at h₂
  omega

theorem reach (hp : Starts P 6) (hq : Starts Q 10)
    (hj : localJac 30 18 Q P = x K^46*W) (hn : (border W).eval 0 ≠ 0)
    (hs : Bound (inward 28 10) Q (-280)) : Bound (inward 3 1) Q (-30) := by
  obtain ⟨a,b,ha,hb,hle,hw,hh⟩ := slope hq (by decide) (by decide : 0 < 30)
  rcases hle.eq_or_lt with he|ht
  · exact weaken (u := 3) (v := 1) hw hb (by omega)
  obtain ⟨hc,hw'⟩ := hh ht
  exact ((late hw' ha hb ht hs).not_ge (width hp hq ha hb ht hc hw' hw hj hn)).elim

omit [IsAlgClosed K] in
theorem partner (hp : Starts P 6) (hq : Starts Q 10)
    (hj : localJac 30 18 Q P = x K^46*W) (hn : (border W).eval 0 ≠ 0)
    (hs : Bound (inward 3 1) Q (-30)) : Bound (inward 3 1) P (-18) := by
  obtain ⟨A,g,hg⟩ := layer_exists 3 1 18 hp.nonzero
  let f := border (reindex (inward 3 1) (-30) 1 Q)
  have hf : Layer 3 1 30 Q 0 f :=
    ⟨hq.top (a := 3) (b := 1) hs,(hs.border_reindex 1).symm⟩
  have hA : A ≤ 0 := by
    by_contra! hA
    have hL := GD.unit_layer (a := 3) (b := 1) (n := 46) (E := 30) (F := 18)
      (by decide) (by decide) hn hj
    have hr := hf.rel hg hL (by norm_num; omega)
    have hd : f.natDegree = 10 := hq.column_degree (a := 3) (b := 1) (by decide) (by decide) hs
    unfold RowRel at hr
    rw [Int.cast_zero,zero_mul,zero_mul,eq_comm,mul_eq_zero] at hr
    exact hr.elim (mul_ne_zero (Int.cast_ne_zero.mpr hA.ne') (hg.ne (by decide)))
      (mt Polynomial.derivative_eq_zero.mp (by rw [hd]; decide))
  exact hg.top.bound.mono (by omega)

theorem paths {z : K} (hp : Starts (center z P) 6) (hq : Starts (center z Q) 10)
    (hj : localJac 18 30 P Q = x K^46*W) (hn : (border W).eval z ≠ 0) :
    ∃ p : Polynomial K, p.eval 0 = z ∧
      Bound (inward 3 1) (subst (x K) (y K+along p) P) (-18) ∧
      Bound (inward 3 1) (subst (x K) (y K+along p) Q) (-30) := by
  have he : localJac 30 18 Q P = x K^46*(-W) := by
    unfold localJac at hj ⊢
    linear_combination -hj
  have he' : localJac 30 18 (center z Q) (center z P) = x K^46*center z (-W) := by
    rw [center,localJac_subst_y,he]; simp [y]
  have hz : (border (center z (-W))).eval 0 ≠ 0 := by simp [border_center,eval_comp,hn]
  obtain ⟨U,path,hs,hb⟩ := GD.unit_until (E := 30) (F := 18) (c := 2) (L := 28)
    hq (by decide) (by decide) he' hz (by decide) (by decide +kernel)
  obtain ⟨p,ht,rfl⟩ := J2.Light.arc path
  let σ := subst (x K) (y K+along p)
  have hs' : Starts (σ P) 6 := by
    unfold σ
    constructor <;> rw [border_subst,map_add,border_y,border_along,ht,← border_center]
    · exact hp.ne
    · exact hp.ord
  have he'' : localJac 30 18 (σ Q) (σ P) = x K^46*σ (-W) := by
    unfold σ
    rw [localJac_subst_y,he]
    simp [y,along_dy]
  have hn' : (border (σ (-W))).eval 0 ≠ 0 := by
    unfold σ
    rw [border_subst,map_add,border_y,border_along,ht,← border_center]
    exact hz
  have hh := reach hs' hs he'' hn' hb
  exact ⟨p,ht,partner hs' hs he'' hn' hh,hh⟩

end Light

variable {K : Type*} [Field K] {P Q : Plane K}

def shift (c a m : K) : Plane K :=
  y K+MvPolynomial.C c+MvPolynomial.C a*x K+MvPolynomial.C m*x K^2

def translated (c a m : K) := subst (x K) (shift c a m)

def near (c a m : K) : Plane K :=
  MvPolynomial.C c+MvPolynomial.C a*x K+MvPolynomial.C m*x K^2+y K*x K^3

theorem shift_trunc {p : Polynomial K} {E : ℕ} (c : K) (hc : p.eval 0 = c)
    (h : Bound (inward 3 1) (subst (x K) (y K+along p) P) (-↑E)) :
    Bound (inward 3 1) (translated c (p.coeff 1) (p.coeff 2) P) (-↑E) := by
  have he : X^3 ∣ (C c+C (p.coeff 1)*X^1+C (p.coeff 2)*X^2)-p := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i <;> simp [coeff_zero_eq_eval_zero,hc]
  obtain ⟨q,hq⟩ := he
  have hb : Bound (inward 3 1) (y K+x K^3*along q) (-3) :=
    (bound_y _ _).add (((bound_x _ _).pow 3).mul (nonpos (along q) 3 1))
  have ht := h.subst (bound_x _ _) hb
  rw [subst_subst,subst_x,map_add,subst_y,subst_along] at ht
  have he' := congrArg along hq
  simp only [map_sub,map_add,map_mul,map_pow,along_X,along_C,pow_one] at he'
  rw [← he',show y K+(MvPolynomial.C c+MvPolynomial.C (p.coeff 1)*x K+
      MvPolynomial.C (p.coeff 2)*x K^2-along p)+along p = shift c (p.coeff 1) (p.coeff 2) by
    unfold shift; ring] at ht
  exact ht

variable [CharZero K] [IsAlgClosed K]

theorem light {δ J B c : K} (hn : J ≠ 0) (hc : c ≠ 0) (hp : Starts (center c P) 6)
    (hq : Starts (center c Q) 10) (hj : localJac 18 30 P Q = x K^46*rhs J δ B) :
    ∃ a m, Bound (inward 3 1) (translated c a m P) (-18) ∧
      Bound (inward 3 1) (translated c a m Q) (-30) := by
  obtain ⟨p,he,hp',hq'⟩ := Light.paths hp hq hj (by simp [rhs,hn,hc])
  exact ⟨_,_,shift_trunc (E := 18) c he hp',shift_trunc (E := 30) c he hq'⟩

end J2.TwoTen.Ten
