module

public import J2.Sixfold392.Strip
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Unique reading in the quadratic basis -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def pairMap (V : Plane K) : Plane K × Plane K →ₗ[K] Plane K where
  toFun p := subst (x K) V p.1 + y K*subst (x K) V p.2
  map_add' p q := by simp [mul_add]; ring
  map_smul' t p := by simp [smul_add]

private theorem subst_inj (hv : border V = Polynomial.X*(Polynomial.X-Polynomial.C a))
    (h : subst (x K) V P = 0) : P = 0 := by
  by_contra hn
  obtain ⟨i,T,rfl,ht⟩ := first_nonzero_row hn
  rw [map_mul,map_pow,subst_x] at h
  have he := congrArg border ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (X_ne_zero (R := K) (0:Fin 2))))
  rw [border_subst,hv,map_zero] at he
  by_cases hd : (border T).natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.C_comp,
      ← Polynomial.eq_C_of_natDegree_eq_zero hd] at he
    contradiction
  have hm := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_comp,Polynomial.natDegree_mul Polynomial.X_ne_zero
    (Polynomial.X_sub_C_ne_zero _),Polynomial.natDegree_X,Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_zero] at hm
  omega

theorem pair_left [CharZero K] :
    ∃ L : Plane K →ₗ[K] Plane K × Plane K,
    ∀ P Q : Plane K, L (subst (x K) (quad a b c d t) P +
      y K*subst (x K) (quad a b c d t) Q) = (P,Q) := by
  let V := quad a b c d t
  have hk : LinearMap.ker (pairMap V) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨P,Q⟩ he
    change subst (x K) V P + y K*subst (x K) V Q = 0 at he
    have hv : subst (x K) (phi a b c-y K) V = V := by
      simp only [V,quad,phi,map_add,map_sub,map_mul,map_pow,subst_x,subst_C,subst_y]
      ring
    have hs := congrArg (subst (x K) (phi a b c-y K)) he
    simp only [map_add,map_mul,subst_subst,subst_x,hv,subst_y,map_zero] at hs
    have hn : 2*y K-phi a b c ≠ 0 := by
      intro h
      rw [two_mul] at h
      have hu := congrArg (pderiv (1 : Fin 2)) h
      norm_num [x,y,phi] at hu
    have hq : Q = 0 := by
      apply subst_inj (V := V) quad_border
      apply (mul_eq_zero.mp (show (2*y K-phi a b c)*subst (x K) V Q = 0 by
        linear_combination he-hs)).resolve_left hn
    subst Q
    simp only [map_zero,mul_zero,add_zero] at he
    exact Prod.ext (subst_inj quad_border he) rfl
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  exact ⟨L,fun P Q => DFunLike.congr_fun hL (P,Q)⟩


def atom (V : Plane K) (s : Cell) :=
  (if s.odd then y K else 1)*(x K^s.i*V^s.j)

def Tap (V : Plane K) (s : Cell) (F : Plane K →ₗ[K] K) : Prop :=
  ∀ u : Cell, F (atom V u) = if u = s then 1 else 0

theorem tap [CharZero K] (s : Cell) :
    ∃ F : Plane K →ₗ[K] K, Tap (quad a b c d t) s F := by
  obtain ⟨L,hL⟩ := pair_left (a := a) (b := b) (c := c) (d := d) (t := t)
  let E : Plane K →ₗ[K] K :=
    { toFun := fun P => entry P s.i s.j
      map_add' := fun _ _ => entry_add ..
      map_smul' := by intros; simp [entry] }
  refine ⟨E.comp ((if s.odd then LinearMap.snd K _ _ else LinearMap.fst K _ _).comp L),?_⟩
  rintro ⟨i,j,o⟩
  have h₁ := hL (x K^i*y K^j) 0
  have h₂ := hL 0 (x K^i*y K^j)
  simp only [map_zero,mul_zero,zero_add,add_zero,map_mul,map_pow,subst_x,subst_y] at h₁ h₂
  have hm : entry (x K^i*y K^j) s.i s.j = if i = s.i ∧ j = s.j then 1 else 0 := by
    simpa using entry_monomial (1:K) i j s.i s.j
  obtain ⟨l,k,p⟩ := s
  cases o <;> cases p <;> simp [atom,h₁,h₂,Cell.mk.injEq] <;> exact hm

theorem scaleF (F : Plane K →ₗ[K] K) (a : K) (P : Plane K) :
    F (C a*P) = a*F P := by
  simpa [Algebra.smul_def] using F.map_smul a P

end J2.Sixfold392
