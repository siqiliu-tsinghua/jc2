module

public import J2.TwoForty.Eleven.Shear

/-! # Reading the two angle polynomials and fixing the first variation -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial Moment Residue

variable {K : Type*} [Field K] {P Q A B : Plane K} {f : Polynomial K}
    {m M n N i j h k u v : ℕ} {J : K}


def op (n : ℕ) (a : Polynomial K) := 3*GD.radial a-(n:Polynomial K)*a

theorem op_coeff (n i : ℕ) (a : Polynomial K) :
    (op n a).coeff i = (3*(i:K)-n)*a.coeff i := by
  rw [op,coeff_sub,← map_ofNat C (n := 3),← map_natCast C,coeff_C_mul,coeff_C_mul,
    GD.radial_coeff]
  ring

structure Input (P Q A B : Plane K) (b t κ : K) : Prop where
  main : Eleven.Angle (border P) (border Q) κ
  jac : localJac 3 4 P Q = MvPolynomial.C (-κ)*y K
  left : Bound (axis 1) P 9
  right : Bound (axis 1) Q 12
  bn : b ≠ 0
  weight : 8*b*t = 1
  lead : (border P).coeff 9 = b^3
  leadQ : (border Q).coeff 12 = b^4
  top2 : (coeffX P 2).coeff 9 = 3*b
  top3 : (coeffX P 3).coeff 9 = 1
  low2 : (coeffX P 2).coeff 0 = 0
  lowQ : (coeffX Q 2).coeff 0 = 0
  low3 : (coeffX Q 3).coeff 0 = 0
  p1 : coeffX P 1 = C t*op 3 (border P)
  q1 : coeffX Q 1 = C t*op 4 (border Q)
  a : Bound (axis 1) A 4
  bnd : Bound (axis 1) B 7
  first : Low (y K*Q-P*A) 9
  second : Low (y K*(P*P)-Q*B) 12
  m₁ : entry A 2 0 = 0
  m₂ : entry A 3 0 = 0
  m₃ : entry B 3 0 = 0

variable [CharZero K] [IsAlgClosed K]

theorem input (h : InnerEleven P Q f J) (hp : Bound (axis 0) P 9)
    (hq : Bound (axis 0) Q 12) :
    ∃ (U V A B : Plane K) (b t κ : K), Input U V A B b t κ := by
  have p : Window P 9 36 33 := ⟨⟨hp,h.hp⟩,h.column.tie.first⟩
  have q : Window Q 12 48 44 := ⟨⟨hq,h.hq⟩,h.column.tie.second⟩
  obtain ⟨β,hβ,hf⟩ := h.column.shape
  let b := -β
  have hb : b ≠ 0 := neg_ne_zero.mpr hβ
  have ht (i : ℕ) (hi : i ≤ 3) :
      (coeffX (F P) i).coeff 9 = b^(3-i)*((3:ℕ).choose i : ℕ) := by
    rw [p.top (by omega),h.first,hf,sub_eq_add_neg,← map_neg,mul_pow,← pow_mul,
      add_comm 33 i,coeff_X_pow_mul _ (11*3) i,coeff_X_add_C_pow]
  have h₀ := ht 0 (by decide)
  have h₁ := ht 1 (by decide)
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  norm_num [Nat.choose] at h₀ h₁ h₂ h₃
  have h₄ : (border (G Q)).coeff 12 = b^4 := by
    rw [← coeffX_zero,q.top (by decide),h.second,hf,mul_pow,← pow_mul,add_comm 44 0,
      coeff_X_pow_mul _ (11*4) 0,coeff_zero_eq_eval_zero]
    simp [b]
  have hj := equation p q h.equation
  obtain ⟨h₅,h₆,_⟩ := Eleven.raw_rows (P := F P) (Q := G Q) (J := J)
    (by rw [hj,sub_self]; exact dvd_zero _)
  have hl : Bound (axis 1) (F P) 9 := Window.vertical
  have hr : Bound (axis 1) (G Q) 12 := Window.vertical
  have hg : Eleven.Angle (border (F P)) (border (G Q)) (-J) :=
    ⟨natDegree_eq_of_le_of_coeff_ne_zero (by simpa using hl.horizontal_degree 0)
      (h₀.trans_ne (pow_ne_zero _ hb)),
    natDegree_eq_of_le_of_coeff_ne_zero (by simpa using hr.horizontal_degree 0)
      (h₄.trans_ne (pow_ne_zero _ hb)),by simpa using p.vanish (j := 0) (by decide),
    by simpa using q.vanish (j := 0) (by decide),neg_ne_zero.mpr h.jn,h₅⟩
  obtain ⟨k,c,hp',hq'⟩ := hg.linear (p.vanish (by decide)) (q.vanish (by decide)) h₆
    (hl.horizontal_degree 1)
  let t := k/3
  have he : coeffX (F P) 1 = C t*op 3 (border (F P)) := by
    have hk : (3:Polynomial K)*C t = C k := by
      rw [← map_ofNat C (n := 3),← map_mul]; simp only [t]; field_simp
    rw [hp',op,GD.radial,← hk]
    push_cast
    ring
  have hw : 8*b*t = 1 := by
    rw [he,coeff_C_mul,op_coeff,h₀] at h₁
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    push_cast at h₁
    linear_combination h₁/3
  obtain ⟨w,hv⟩ := adjusted_column h hp hq (c/3)
  let V := adjusted P Q (c/3)
  have q' : Window V 12 48 44 := ⟨⟨hv,w.hq⟩,w.column.tie.second⟩
  obtain ⟨ha,hb'⟩ := adjusted_rows (Q := Q) p (c/3)
  obtain ⟨A,B,l⟩ := w.quotients
  obtain ⟨hA,hB,hC⟩ := w.moments hp hv l
  have a : Window A 4 17 16 := ⟨l.a,l.wa⟩
  have d : Window B 7 30 28 := ⟨l.b,l.wb⟩
  obtain ⟨p',hs⟩ := p.product p
  have hd := l.divB
  rw [pow_two] at hd
  have hm := clear q' p' d (by decide) rfl rfl rfl hd
  rw [hs] at hm
  refine ⟨F P,G V,L A,D B,b,t,-J,by rw [ha]; exact hg,
    by rw [neg_neg]; exact equation p q' w.equation,hl,Window.vertical,hb,hw,h₀,
    by rw [ha,h₄],by rw [h₂,mul_comm],h₃,p.vanish (by decide),q'.vanish (by decide),
    q'.vanish (by decide),he,?_,Window.vertical,Window.vertical,
    clear p q' a (by decide) rfl rfl rfl l.divA,hm,
    (a.read (i := 4) (j := 2) rfl rfl (by decide)).trans hA,
    (a.read (i := 4) (j := 3) rfl rfl (by decide)).trans hB,
    (d.read (i := 7) (j := 3) rfl rfl (by decide)).trans hC⟩
  rw [hb',ha,op,GD.radial]
  have hc : (3:Polynomial K)*C (c/3) = C c := by rw [← map_ofNat C (n := 3),← map_mul]; field_simp
  have hk : (3:Polynomial K)*C t = C k := by rw [← map_ofNat C (n := 3),← map_mul]; simp only [t]; field_simp
  push_cast
  apply mul_left_cancel₀ (show (3:Polynomial K) ≠ 0 by norm_num)
  linear_combination hq'-border (F P)*hc-(3*X*derivative (border (G Q))-4*border (G Q))*hk

end J2.TwoForty.AtEleven
