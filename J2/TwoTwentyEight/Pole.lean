module

public import J2.TwoTwentyEight.Cleared
public import J2.TwoTwentyEight.Read
public import J2.TwoTwentyEight.Noncancel

/-! # The fourth residue as a difference of two endpoint values -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Residue Check

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem slope (hd : (span K^6*f).natDegree ≤ 13) :
    (span K^6*f).coeff 13 = f.eval 1 - f.eval 0 := by
  have hh : (span K^6).natDegree = 12 := by rw [natDegree_pow,span_degree]
  have hf : f.natDegree ≤ 1 := by
    by_cases he : f = 0
    · simp [he]
    rw [natDegree_mul (span_monic.pow 6).ne_zero he,hh] at hd
    omega
  have he : f = C (f.coeff 0)+C (f.coeff 1)*X := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < 2 by omega)]
    simp [Finset.sum_range_succ]
  have hx := (span_monic (K:=K) |>.pow 6).coeff_natDegree
  rw [hh] at hx
  have hn := coeff_eq_zero_of_natDegree_lt (show (span K^6).natDegree < 13 by omega)
  conv_lhs => rw [he]
  rw [mul_add,← mul_assoc,coeff_add,coeff_mul_C,hn,coeff_mul_X,coeff_mul_C,hx]
  conv => rhs; rw [he]
  simp

theorem Cleared.dvd (c : Cleared P Q Z) (h : Sevens P Q f J) (hk : 2*i+l ≤ 14) :
    span K^l ∣ coeffX Z i :=
  ends_dvd (k := 14) (fun _ _ e => c.low h e) hk

theorem Cleared.pole_at {w : K} (c : Cleared P Q Z) (h : Sevens P Q f J)
    (hpoly : AtIndex P Q 32 100 4 w) :
    w = entry (center 1 Z) 4 6-entry (center 0 Z) 4 6 := by
  obtain ⟨B,u,v,b⟩ := h.prepare
  obtain ⟨U,L,hu,ha,hb⟩ := b.proper_at (k := 13) (by decide) den_monic (h.quiet b)
    c.relation hpoly (by decide) (by decide)
  obtain ⟨V,hV⟩ := c.dvd h (i := 4) (l := 6) (by decide)
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have hf : U = span K^6*(V-span K*coeffX L 4) := by
    rw [hb,coeffX_sub,hV,den,coeffX_vertical_mul,pow_succ (span K) 6,mul_sub,mul_assoc]
  rw [hf] at hu ha
  rw [← ha,slope hu,e₁.value hV,e₀.value hV,e₀.six,one_pow]
  simp [span]

theorem Sevens.pole_at {w : K} (h : Sevens P Q f J) (hpoly : AtIndex P Q 32 100 4 w) :
    w ≠ 0 := by
  obtain ⟨Z,c⟩ := h.clear
  obtain ⟨M,hm⟩ := h.factor
  obtain ⟨a,b,hb,hM,A,hA,ha,hb'⟩ := hm.split_place h
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  obtain ⟨d,σ,t⟩ := (c.site h hm e₀).normalize
  obtain ⟨e,τ,r⟩ := (c.site h hm e₁).normalize
  have h₀ : -1*M.eval 0 = -b⁻¹ := by simp [hM,quadratic]
  have h₁ : 1*M.eval 1 = b⁻¹*(1+a+b) := by simp [hM,quadratic]
  rw [h₀] at t
  rw [h₁] at r
  have hv : Good.Red A (1+a+b) 4276 := by
    have ht := ((Good.Red.one A).add ha).add hb'
    norm_num at ht
    exact ht
  have ht := t.quotient 4 6 rfl
  have hr := r.quotient 4 6 rfl
  rw [entry_scale] at ht hr
  rw [c.pole_at h hpoly]
  intro he
  apply t.nonzero r (inv_ne_zero hb) hv (n := 4) (Or.inl rfl)
  apply mul_left_cancel₀ (inv_ne_zero hb)
  change _*(_*value σ (label (32+4))) = _*(_*(_*value τ (label (32+4))))
  linear_combination ht+hr-he

theorem Sevens.pole {W : Polynomial K} (h : Sevens P Q f J) (hpoly : Poly P Q 32 W) :
    W.coeff 4 ≠ 0 := by
  obtain ⟨_,_,he,_,hc⟩ := hpoly.jet (by decide) (by decide : 0 < 100)
  exact h.pole_at ⟨_,_,he,hc 4 (by decide)⟩

theorem Twin.pole (h : Twin P Q R f J) : entry R 4 31 ≠ 0 := by
  have he := h.core.pole h.table.poly
  rw [slice_coeff] at he
  exact he

theorem Twin.cases (h : Twin P Q R f J) :
    ∃ U V W, Twin U V W f J ∧
      (Bound (axis 0) U 8 ∨ Poles.QuadraticPair U 32 8) := by
  obtain ⟨U,V,W,g,_,hU⟩ := seven_cases h.toData h.leftRoot h.pole
  exact ⟨U,V,W,⟨g,h.leftRoot,h.rightRoot,h.simple⟩,hU⟩

end J2.TwoTwentyEight
