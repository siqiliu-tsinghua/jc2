module

public import J2.Residue.Compare
public import J2.Residue.Derivative

/-! # Changing lower coefficients of rational residue tests -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R S U V G : Plane K} {A B : Polynomial K}
    {m j l E F u i N : ℕ}

/-- The rational coefficient of Y⁻¹ in Q/P vanishes. -/
def NullResidue (P Q : Plane K) (m : ℕ) : Prop :=
  ∃ A R, A ≠ 0 ∧ Fraction P Q m A R ∧ slice R (m-1) = 0

/-- Vanishing against all polynomials in Y of degree strictly below j. -/
def Below (P Q : Plane K) (m j : ℕ) : Prop :=
  ∀ {G : Plane K}, Low G j → NullResidue P (G*Q) m

theorem Fraction.times (h : Fraction P Q m A R) (p : Polynomial K) :
    Fraction P (along p*Q) m A (along p*R) := by
  obtain ⟨L,hL⟩ := h.data
  refine ⟨((along_bound _).mul h.low).mono (by omega),along p*L,?_⟩
  linear_combination along p*hL

theorem NullResidue.times (h : NullResidue P Q m) (p : Polynomial K) :
    NullResidue P (along p*Q) m := by
  obtain ⟨A,R,hA,g,hr⟩ := h
  exact ⟨A,_,hA,g.times p,by rw [slice_along_mul,hr,mul_zero]⟩

theorem NullResidue.sub (h : NullResidue P Q m) (g : NullResidue P U m) :
    NullResidue P (Q-U) m := by
  obtain ⟨A,R,hA,t,hr⟩ := h
  obtain ⟨B,S,hB,s,hs⟩ := g
  exact ⟨_,_,mul_ne_zero hA hB,t.difference s,by
    rw [slice_sub,slice_along_mul,slice_along_mul,hr,hs,mul_zero,mul_zero,sub_zero]⟩

theorem Below.start : Below P Q m 0 := by
  intro G hg
  have hz : G = 0 := by
    apply slice_ext
    intro l
    rw [low_iff.mp hg l (Nat.zero_le _)]
    simp [slice,stripe]
  rw [hz,zero_mul]
  exact ⟨1,0,one_ne_zero,⟨by intro d hd; simp at hd,0,by simp⟩,by simp [slice,stripe]⟩

theorem Below.succ (h : Below P Q m j) (g : NullResidue P (y K^j*Q) m) :
    Below P Q m (j+1) := by
  intro G hg
  have hb : Bound (axis 1) G j := hg.mono (by omega)
  have hl : Low (along (slice G j)*y K^j-G) j :=
    ((along_term_bound _ _).sub hb).drop_slice (by rw [slice_sub,slice_along_term]; simp)
  have hu := (g.times (slice G j)).sub (h hl)
  rwa [← mul_assoc,sub_mul,sub_sub_cancel] at hu

theorem Below.monomial (h : Below P Q m j) (hl : l < j) :
    NullResidue P (y K^l*Q) m :=
  h ((bound_y_pow _ _).mono (by omega))

theorem Below.of_monomials (h : ∀ l < j, NullResidue P (y K^l*Q) m) :
    Below P Q m j := by
  induction j with
  | zero => exact start
  | succ j ih => exact Below.succ (ih fun l hl => h l (by omega)) (h j (by omega))

/-- Lower moments can be changed separately in every local computation. -/
theorem Below.replace (h : Below P Q m j) (g : Fraction P (y K^j*Q) m A R)
    (hg : Bound (axis 1) G j) :
    ∃ B S, B ≠ 0 ∧ Fraction P (G*Q) m (A*B) S ∧
      slice S (m-1) = B*(slice G j*slice R (m-1)) := by
  have hl : Low (along (slice G j)*y K^j-G) j :=
    ((along_term_bound _ _).sub hg).drop_slice (by rw [slice_sub,slice_along_term]; simp)
  obtain ⟨B,T,hB,t,ht⟩ := h hl
  have hu := (g.times (slice G j)).difference t
  rw [← mul_assoc,sub_mul,sub_sub_cancel] at hu
  exact ⟨B,_,hB,hu,by rw [slice_sub,slice_along_mul,slice_along_mul,slice_along_mul,ht,
    mul_zero,sub_zero]⟩

theorem Below.scale (h : Below P Q m j) (hp : scaleY (X^u) P = x K^E*U)
    (hq : scaleY (X^u) Q = x K^F*V) : Below U V m j := by
  apply Below.of_monomials
  intro l hl
  obtain ⟨A,R,ha,g,hr⟩ := Below.monomial h hl
  have he : scaleY (X^u) (y K^l*Q) = x K^(u*l+F)*(y K^l*V) := by
    rw [map_mul,hq,map_pow,show scaleY (X^u) (y K) = x K^u*y K by
      rw [scaleY,subst_y,map_pow,along_X],mul_pow,← pow_mul,pow_add]
    ring
  exact ⟨_,_,mul_ne_zero ha (pow_ne_zero _ X_ne_zero),g.scale hp he,
    by rw [slice_scaleY,hr,mul_zero]⟩

theorem Below.move (h : Below P Q m j) (hm : 0 < m) (p : Polynomial K) :
    Below (subst (x K) (moveY p) P) (subst (x K) (moveY p) Q) m j := by
  intro G hg
  obtain ⟨A,R,ha,g,hr⟩ := h (hg.subst (bound_x _ _) (bound_moveY (-p)))
  have hv := g.move p
  rw [map_mul,subst_subst,subst_x,show subst (x K) (moveY p) (moveY (-p)) = y K by
    rw [moveY,moveY,map_sub,subst_y,subst_along,map_neg]; ring,subst_id] at hv
  have hb : Bound (axis 1) R (↑(m-1:ℕ)) := g.low.mono (by omega)
  exact ⟨_,_,ha,hv,by rw [hb.slice_moveY,hr]⟩

end J2.Residue
