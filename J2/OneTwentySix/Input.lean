module

public import J2.Poles.Forced
public import J2.Poles.Reverse

/-! # The support in the fivefold chart in degree 126 -/

@[expose] public section
noncomputable section
namespace J2.OneTwentySix
open Poles Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R H : Plane K} {J z : K} {f : Polynomial K}

def facePoly (z : K) := X^5*(X+C z)^2

structure Band (e : ℕ) (P : Plane K) (z : K) : Prop where
  upper : Bound (dir 1 2) P (14*e)
  lower : Bound (dir 3 (-2)) P (2*e)
  edge : ∀ i j : ℕ, i+2*j = 14*e → entry P i j = (facePoly z ^ e).coeff j

omit [CharZero K] [IsAlgClosed K] in
theorem band (e : ℕ) (hu : Level (dir 1 2) P (7*e))
    (hv : Bound (inward 8 3) P (-(8*(5*e:ℕ):ℤ)))
    (hp : border P = facePoly z ^ e) :
    Band e (reindex (dir 1 2) (14*e) 1 P) z := by
  have hb : Bound (dir 1 2) P (14*e) := by
    unfold Level at hu
    rw [dir_one] at hu
    exact hu.mono (by omega)
  refine ⟨hb.invert_level,?_,?_⟩
  · have hh := hb.reverse_slope hv
    rw [show (3:ℤ)*2-8 = -2 by decide,show (3:ℤ)*(14*e)+ -(8*(5*e:ℕ):ℤ) = 2*e by omega] at hh
    exact hh
  · intro i j he
    rw [hb.reverse_edge (by omega : (i:ℤ)+j*2 = 14*e),hp]

theorem direct (h : Data 2 3 14 6 7 8 P Q R f J)
    (hz : z ≠ 0) (ht : f.rootMultiplicity z = 5) (h₀ : f.rootMultiplicity 0 = 2) :
    ∃ U V, Upper 14 21 2 6 U V (facePoly z^2) (facePoly z^3) J ∧
      Bound (inward 8 3) U (-80) ∧ Bound (inward 8 3) V (-120) ∧ Level (dir 1 8) U 14 := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart ht (by decide)).forced (a := 8) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  have hf : f.comp (X+C z) = facePoly z := by
    rw [two_roots h.monic hz h.degree h₀ ht,mul_comp,pow_comp,pow_comp,
      sub_comp,X_comp,C_comp,add_sub_cancel_right,facePoly,mul_comm]
  have hn : facePoly z ≠ 0 := hf ▸ mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have hd : (facePoly z).natDegree = 7 := by
    rw [← hf,natDegree_comp,h.degree,natDegree_X_add_C,mul_one]
  have hm : (facePoly z).rootMultiplicity 0 = 5 := by
    rw [← hf,rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree,ht]
  refine ⟨U,V,⟨?_,?_,pow_ne_zero 2 hn,pow_ne_zero 3 hn,by decide,by decide,
    by rw [natDegree_pow,hd],?_,by decide,by decide,by norm_num; intros; omega,h.jn,
    path.keep (h.centered z)⟩,t.first,t.second,?_⟩
  · rw [path.border_eq.1,border_center,h.first,pow_comp,hf]
  · rw [path.border_eq.2,border_center,h.second,pow_comp,hf]
  · apply not_full_of_order (pow_ne_zero _ hn) (z := 0)
    · rw [order_pow hn,hm]; decide
    · rw [order_pow hn,hm,natDegree_pow,hd]; decide
  · have hu := h.table.first.subst (bound_x _ _) (bound_center (by decide) z)
    have hv := h.table.second.subst (bound_x _ _) (bound_center (by decide) z)
    exact (path.bounds (w := dir 1 8) (by intro i _ hi; rw [dir_zero,dir_one]; omega) hu hv).1

theorem input (h : Branch P Q H z 42 2 3 35 7 7 1 14 6 5) :
    ∃ U V : Plane K, ∃ α J : K, α ≠ 0 ∧ J ≠ 0 ∧ Band 2 U α ∧ Band 3 V α ∧
      jac U V = MvPolynomial.C J*x K^3 := by
  obtain ⟨A,B,R,f,J,w,ht,h₀⟩ := Poles.input h (γ := 8) rfl (by decide)
  have hz := pow_ne_zero 7 h.root_ne
  obtain ⟨U,V,hh,hp,hq,hs⟩ := direct w hz ht (by have := h.col_zero; omega)
  obtain ⟨F,G,hu,hv,hv',hf,hg⟩ := hh.lower (by decide) hs (by
    intro i hi; rw [inward_zero,inward_one]; omega) hp hq
  exact ⟨_,_,_,J,hz,hu.jn,band 2 hf hv hu.first,band 3 hg hv' hu.second,
    reverse_source hf hg hu.equation (by decide)⟩

end J2.OneTwentySix
