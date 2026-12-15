module

public import J2.DoubleSeven.Rows

/-! # First and second angular variations on arbitrary proper rows -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K] {P Q R Z W : Plane K}
    {z ε J m u w a b c d α p ν r s : K} {i j k : ℕ}
    {F G H A B D L M N f g : K[X]}

open TwoTwentyEight
open Check (value)

omit [CharZero K] in
private theorem margin (e : EndPoint z ε) (h : k ≤ 4) (f : K[X]) :
    let T := span K^(7-k)*f
    T.eval z = 0 ∧ (derivative T).eval z = 0 ∧ (derivative (derivative T)).eval z = 0 := by
  have hz : (span K).eval z = 0 := by rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [span]
  have hg : 7-k = (4-k)+3 := by omega
  dsimp only
  rw [hg,pow_add,pow_succ _ 2,pow_succ _ 1,pow_one]
  simp only [derivative_mul,derivative_add,eval_add,eval_mul,hz,mul_zero,zero_mul,add_zero,and_self]

omit [CharZero K] in
theorem Profile.read (v : Profile Z i k f) (e : EndPoint z ε)
    (h : Site P Q (MvPolynomial.C ε*center z Z) m J)
    (hk : k = 0 ∨ k = 2 ∨ k = 4) (hi : 2*i+k = 14) (c : K) :
    let W := MvPolynomial.C ε*center z Z
    let F := line 14 0 W
    let G := line 14 1 W
    D2 z ε f F (firstRow ε c F G) (secondRow ε F G (line 14 2 W)) k := by
  obtain ⟨V,hV⟩ := v.rem
  have he : coeffX Z i = span K^k*(f+span K^(7-k)*V) := by
    rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : k ≤ 7),← hV,add_sub_cancel]
  have hs := read_D2 e h he hk hi c
  obtain ⟨hv,hd,hd'⟩ := margin e (by omega : k ≤ 4) V
  obtain ⟨h₁,h₂,h₃⟩ := hs
  simp only [derivative_add,eval_add,hv,hd,hd',add_zero] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

/-- The first and second derivatives after removing the factor from
the opposite endpoint of the denominator. -/
def diff₁ (k : ℕ) (ε z : K) (F : K[X]) :=
  2*ε*(derivative F).eval z+(2*(k:K)-14)*F.eval z

def diff₂ (k : ℕ) (ε z : K) (F : K[X]) :=
  2*(derivative (derivative F)).eval z+(4*(k:K)-28)*ε*(derivative F).eval z+
    (2*k*((k:K)-1)-28*k+112)*F.eval z

omit [CharZero K] in
theorem D2.scale (s : D2 z ε (C α*F) A B D k) (e : EndPoint z ε) :
    A.coeff k = ε*α*F.eval z ∧ B.coeff (k+1) = α*diff₁ k ε z F ∧
      D.coeff (k+2) = ε*α*diff₂ k ε z F := by
  obtain ⟨h₁,h₂,h₃⟩ := s
  simp only [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C] at h₁ h₂ h₃
  refine ⟨by rw [h₁,mul_assoc],?_,?_⟩
  · rw [h₂,diff₁]; ring
  rw [h₃,diff₂]
  linear_combination -(4*(k:K)-28)*α*(derivative F).eval z*e.sq

/-- The first and second variations expressed on the normalized rows. -/
structure Flow (F G H : K[X]) (ε z u w a b : K) : Prop where
  g₀ : diff₁ 4 ε z F + 2*u + 7*w*F.eval z = 0
  g₁ : diff₁ 2 ε z G + 6*u*F.eval z + 11*w*G.eval z = 0
  g₂ : diff₁ 0 ε z H + 10*u*G.eval z + 15*w*H.eval z = 0
  h₀ : 6*diff₂ 4 ε z F + 12*w*diff₁ 4 ε z F + 4*a + 12*b*F.eval z = 0
  h₁ : 6*diff₂ 2 ε z G + 12*u*diff₁ 4 ε z F + 24*w*diff₁ 2 ε z G +
    10*a*F.eval z + 18*b*G.eval z = 0
  h₂ : 6*diff₂ 0 ε z H + 24*u*diff₁ 2 ε z G + 36*w*diff₁ 0 ε z H +
    16*a*G.eval z + 24*b*H.eval z = 0

omit [CharZero K] in
theorem Raw.flow (t : Raw A B D u w a b) (e : EndPoint z ε) (ha : α ≠ 0)
    (h₀ : A.coeff 6 = ε*α) (h₁ : D2 z ε (C α*F) A B D 4)
    (h₂ : D2 z ε (C α*G) A B D 2) (h₃ : D2 z ε (C α*H) A B D 0) :
    Flow F G H ε z (ε*u) (ε*w) a b := by
  have hn : ε ≠ 0 := by intro hg; have := e.sq; simp [hg] at this
  obtain ⟨a₀,a₁,a₂⟩ := h₁.scale e
  obtain ⟨b₀,b₁,b₂⟩ := h₂.scale e
  obtain ⟨c₀,c₁,c₂⟩ := h₃.scale e
  norm_num only at a₁ a₂ b₁ b₂ c₁ c₂
  obtain ⟨p,q,r,s,t,v⟩ := t
  rw [h₀,a₀,a₁] at p
  rw [a₀,b₀,b₁] at q
  rw [b₀,c₀,c₁] at r
  rw [a₂,a₁,h₀,a₀] at s
  rw [b₂,a₁,b₁,a₀,b₀] at t
  rw [c₂,b₁,c₁,b₀,c₀] at v
  constructor
  · apply mul_left_cancel₀ ha; linear_combination p
  · apply mul_left_cancel₀ ha; linear_combination q
  · apply mul_left_cancel₀ ha; linear_combination r
  · apply mul_left_cancel₀ (mul_ne_zero hn ha)
    linear_combination s + 12*w*α*diff₁ 4 ε z F*e.sq
  · apply mul_left_cancel₀ (mul_ne_zero hn ha)
    linear_combination t + (12*u*α*diff₁ 4 ε z F+24*w*α*diff₁ 2 ε z G)*e.sq
  · apply mul_left_cancel₀ (mul_ne_zero hn ha)
    linear_combination v + (24*u*α*diff₁ 2 ε z G+36*w*α*diff₁ 0 ε z H)*e.sq

theorem Rows.flow (h : Rows Z α F G H) (t : Clearing P Q Z)
    (s : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) m J) (e : EndPoint z ε) :
    ∃ u w a b, Flow F G H ε z u w a b := by
  obtain ⟨u,w,a,b,c,g⟩ := t.raw e s
  refine ⟨_,_,_,_,g.flow e h.nz ?_ (Profile.read h.first e s (by decide) rfl c)
    (Profile.read h.second e s (by decide) rfl c) (Profile.read h.third e s (by decide) rfl c)⟩
  rw [line_entry (d := 14) s.z (k := 4) (by decide),entry_scale,Profile.value h.base (by decide) e,
    e.six,one_mul,eval_C]

end J2.DoubleSeven
