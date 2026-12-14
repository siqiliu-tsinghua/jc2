module

public import J2.TwoFiftyTwo.Spectrum.Tip
public import J2.TwoFiftyTwo.Spectrum.Source

/-! # The physical edge condition and the actual quadratic spectrum -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial TwoRoots Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r m : ℕ}
    {z β c d J : K}
    {a e : K} {L : Type*} [Field L] {u v : L}

theorem Side.edge (h : Side P 5 β c d) :
    ∃ b : K, face (dir 1 2) 16 (panel 15 d (moved 15 β c P)) = C b*(x K^14*y K) := by
  let R := face (dir 1 2) 16 (panel 15 d (moved 15 β c P))
  refine ⟨R.coeff (idx 14 1),?_⟩
  rw [← pow_one (y K),← show monomial (idx 14 1) (R.coeff (idx 14 1)) =
    C (R.coeff (idx 14 1))*(x K^14*y K^1) by rw [monomial_pair,idx_left,idx_right]]
  ext l
  rw [coeff_monomial]
  split
  next he => subst l; rfl
  next he =>
    by_contra hn
    obtain ⟨hv,hw⟩ := mem_face_iff.mp (mem_support_iff.mpr hn)
    have := h.polygon hv
    rw [wt_dir] at hw
    exact he (exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega))

theorem line_end (a c e : K) :
    face (dir 1 (-1)) 2 (line a c e) = C e*x K^2+x K^3*y K := by
  have hl : Bound (dir 1 (-1)) (C a+C c*x K) 1 :=
    ((bound_C _ _).mono (by decide)).add ((bound_x _ _).C_mul _)
  have h₁ := face_monomial (dir 1 (-1)) 2 (idx 2 0) e
  have h₂ := face_monomial (dir 1 (-1)) 2 (idx 3 1) (1:K)
  rw [ite_eq_left (by rw [wt_dir,idx_left,idx_right]; decide),monomial_pair,idx_left,idx_right,
    pow_zero,mul_one] at h₁
  rw [ite_eq_left (by rw [wt_dir,idx_left,idx_right]; decide),monomial_pair,idx_left,idx_right,
    pow_one,map_one,one_mul] at h₂
  rw [line,map_add,map_add,hl.face_zero (by decide : (1:ℤ) < 2),zero_add,h₁,h₂]

theorem Side.coefficient (h : Side P 5 β c d)
    (he : pad 15 a c d e (moved 15 β c P) = x K^15*U) :
    entry U 1 0 = entry U 2 1*e := by
  obtain ⟨b,hb⟩ := h.edge
  have hh := (h.lower (n := 16) (by decide)).face_subst
    (bound_x K (dir 1 (-1))) (line_lower a c e)
  change subst (x K) (line a c e) (panel (5*3) d (moved (5*3) β c P)) = x K^15*U at he
  erw [he,x_head K (dir 1 (-1)),line_end,hb] at hh
  simp only [map_mul,subst_C,map_pow,subst_x,subst_y] at hh
  have hv : face (dir 1 (-1)) 16 (x K^15*U) = C (b*e)*x K^16+C b*(x K^17*y K) := by
    erw [hh]
    rw [map_mul]
    ring
  have h₁ := congrArg (fun W => entry W (1+15) 0) hv
  have h₂ := congrArg (fun W => entry W (2+15) 1) hv
  rw [entry_face (by rw [wt_dir,idx_left,idx_right]; decide),entry_pad] at h₁
  rw [entry_face (by rw [wt_dir,idx_left,idx_right]; decide),entry_pad] at h₂
  simp only [entry_add,entry_scale,entry_x,entry_xy_one] at h₁ h₂
  norm_num at h₁ h₂
  rw [h₁,h₂]

structure Pair (U V : Plane K) (a c d e J : K) : Prop where
  source : jac U V = C J*den a c d e
  jn : J ≠ 0
  an : a ≠ 0
  p : Bound (dir 2 1) U 5
  q : Bound (dir 2 1) V 12
  left : Bound (dir 1 (-1)) U 1
  right : Bound (dir 1 (-1)) V 3
  tip : entry U 0 5 ≠ 0
  slope : entry U 1 0 = entry U 2 1*e

theorem pair [CharZero K] [IsAlgClosed K]
    (g : Routed P Q H z 5 12 15 6 15 6 3 1 3 2 5 ⟨15,3,[]⟩) :
    ∃ (U V : Plane K) (a c d e J : K), Pair U V a c d e J := by
  obtain ⟨S,T,β,c,d,hβ,⟨J,hj,hk⟩,p,q,hs⟩ := input g
  have f : Fit β (-β⁻¹) c d (β*(c+d)*c) := ⟨by rw [mul_neg,mul_inv_cancel₀ hβ],rfl⟩
  obtain ⟨U,hu,hu'⟩ := f.exists_output p
  obtain ⟨V,hv,hv'⟩ := f.exists_output q
  exact ⟨U,V,_,_,_,_,_,f.jac hk hu' hv',neg_ne_zero.mpr hj,f.an,
    (p.support hu).1,(q.support hv).1,(p.support hu).2,(q.support hv).2,
    p.leading hs hu,p.coefficient hu⟩

end J2.TwoFiftyTwo.Spectrum
