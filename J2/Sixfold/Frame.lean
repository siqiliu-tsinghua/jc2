module

public import J2.Sixfold.Rows

/-! # Three polynomial problems with a quadratic source -/

@[expose] public section
noncomputable section
namespace J2.Sixfold
open MvPolynomial Residue Cover OneForty Twisted

variable {K : Type*} [Field K] {P Q : Plane K} {a t u v c d J : K} {e : ℕ}

/-- The two simultaneous bounds at the 11/5 split. -/
structure Double (P : Plane K) (e : ℕ) : Prop where
  cap : Bound (dir 1 2) P (↑(e*14:ℕ))
  low : Bound (dir 2 (-1)) P e
  high : Bound (dir 5 (-1)) P (↑(e*4:ℕ))
  first : entry P e e ≠ 0
  last : entry P (e*2) (e*6) ≠ 0

theorem Double.bound (h : Double P e) : Bound (axis 0) P (↑(e*2:ℕ)) := by
  intro m hm
  have h₁ := h.cap m hm
  have h₂ := h.high m hm
  rw [wt_dir] at h₁ h₂
  rw [wt_axis]
  omega

theorem Double.lead (h : Double P e) : coeffX P (e*2) =
    Polynomial.C (entry P (e*2) (e*6))*Polynomial.X^(e*6) := by
  rw [← coeffX_coeff]
  apply polynomial_single
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have h₁ := h.cap _ (mem_support_iff.mpr hn)
  have h₂ := h.high _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at h₁ h₂
  omega

variable [CharZero K]

theorem Side.third (h : Side P e a c d) (ha : a ≠ 0) (he : 0 < e) (ht : Third (near a t u P) e) :
    Double (out a t u e P) e := by
  obtain ⟨hw,hh,h₀⟩ := ht
  have hh' : Bound (inward (↑(11:ℕ)) (↑(5:ℕ))) (near a t u P) (-(↑(66*e:ℕ):ℤ)) := hh
  have hr := h.read ha (by decide : 1 < 5*2) (n := e*4) (m := 66*e) (by omega) (zoom_eq hh')
  refine ⟨h.upper _ _,h.edge ha hw,hr.bound,?_,h.corner ha he ?_⟩
  · rw [Ne,hr.entry_iff ha (by rw [wt_dir,idx_left,idx_right]; omega),border_coeff]
    exact mem_support_iff.mp h₀.mem
  · intro m hm
    have := hh _ hm
    rw [wt_inward] at this ⊢
    omega

theorem Input.eq (h : Input P Q a c d J) (t u : K) :
    jac (out a t u 2 P) (out a t u 3 Q) = C (-J/(2:ℕ))*offset a u := by
  have hh := h.left.cover.source h.right.cover (by decide) h.eqn (j := 1) rfl
  have hc : jac (x K+C t) (offset a u) = 1 := by simp [jac,offset,x,y]
  rw [out,out,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

theorem Input.raw₁ (h : Input P Q a c d J) (hp : First (near a t u P) 2)
    (hq : First (near a t u Q) 3) :
    Raw (out a t u 2 P) (out a t u 3 Q) 3 Polynomial.X := by
  have hn : -J/(2:ℕ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num)
  refine ⟨h.left.first h.an hp,h.right.first h.an hq,row_cap (h.left.upper _ _) (by decide),
    _,_,(-J/(2:ℕ))*(β a u),mul_ne_zero hn (inv_ne_zero (pow_ne_zero 2 h.an)),hn,?_⟩
  rw [h.eq,offset,map_mul,map_mul]
  ring

theorem Input.raw₂ (h : Input P Q a c d J) (hu : u ≠ v)
    (hp : Second (near a t u P) 2) (hq : Second (near a t u Q) 3)
    (hp' : Second (near a t v P) 2) (hq' : Second (near a t v Q) 3) :
    ∃ F G : Plane K, Raw F G 2 (quad K) := by
  let w := (u+v)/2
  let r := β a ((u-v)/2)
  let κ := -J/(2:ℕ)
  have hr : r ≠ 0 := by simp [r,β,h.an,sub_ne_zero.mpr hu]
  have hn : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num)
  refine ⟨_,_,h.left.second h.an (by decide) hp hp' hu,h.right.second h.an (by decide) hq hq' hu,
    row_cap ((h.left.upper _ _).dilate _ _ _) (by decide),κ*r*(a^2)⁻¹,κ*r*r,κ*r*β a w,
    mul_ne_zero (mul_ne_zero hn hr) (inv_ne_zero (pow_ne_zero 2 h.an)),
    mul_ne_zero (mul_ne_zero hn hr) hr,?_⟩
  have hc : jac (x K) (C r*y K) = C r := by simp [jac,x,y]
  change jac (dilate 1 r 1 (out a t w 2 P)) (dilate 1 r 1 (out a t w 3 Q)) = _
  simp only [dilate,map_one,one_mul,jac_subst,hc,h.eq,offset,map_add,map_mul,map_pow,
    subst_C,subst_x,subst_y,κ]
  ring

structure ThirdInput (P Q : Plane K) (a c d J t u : K) : Prop extends Input P Q a c d J where
  first : Double (out a t u 2 P) 2
  second : Double (out a t u 3 Q) 3

theorem reduction [IsAlgClosed K] {H : Plane K} {z : K} (h : Branch P Q H z 56 2 3 42 14 7 2 14 5 6) :
    (∃ F G : Plane K, Raw F G 3 Polynomial.X) ∨
    (∃ F G : Plane K, Raw F G 2 (quad K)) ∨
    ∃ (U V : Plane K) (a c d J t u : K), ThirdInput U V a c d J t u := by
  obtain ⟨U,V,a,c,d,J,g,⟨t,u,hp,hq⟩|⟨t,u,v,hu,hp,hq,hp',hq'⟩|⟨t,u,hp,hq⟩⟩ := input h
  · exact .inl ⟨_,_,g.raw₁ hp hq⟩
  · exact .inr (.inl (g.raw₂ hu hp hq hp' hq'))
  exact .inr (.inr ⟨U,V,a,c,d,J,t,u,g,g.left.third g.an (by decide) hp,
      g.right.third g.an (by decide) hq⟩)

end J2.Sixfold
