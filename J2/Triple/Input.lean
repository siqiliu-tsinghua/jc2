module

public import J2.Degree63
public import J2.Local.Terminal

/-! # Direct triple (48,64). The exact border and the terminal inequality -/

@[expose] public section
noncomputable section
namespace J2.Triple

variable {K : Type*} [Field K] {P Q H : Plane K} {z α p q J : K}

open Polynomial in
def mother (α : K) : Polynomial K := X^3 * (X+C α)

/-- The two border constants are free and nonzero. -/
structure Pair (P Q : Plane K) (α p q J : K) : Prop where
  an : α ≠ 0
  pn : p ≠ 0
  qn : q ≠ 0
  jn : J ≠ 0
  first : border P = Polynomial.C p * mother α ^ 3
  second : border Q = Polynomial.C q * mother α ^ 4
  equation : localJac 12 16 P Q = MvPolynomial.C J * x K^25
  lowP : Bound (inward 5 4) P (-45)
  lowQ : Bound (inward 5 4) Q (-60)

/-- The upper half-plane with slope parameter L. -/
def Upper (P Q : Plane K) (L : ℤ) : Prop :=
  Bound (dir 1 L) P (12*L) ∧ Bound (dir 1 L) Q (16*L)

variable [CharZero K] [IsAlgClosed K]

theorem terminal (h : Chart P Q 3 4 4 3 3) :
    ∃ U V : Plane K, Shifts 3 4 3 3 P Q U V ∧ Chart U V 3 4 4 3 3 ∧ Tie U V 3 4 3 5 4 := by
  obtain ⟨U,V,a,b,d,e,hp,h',t,u,he,_⟩ := h.terminal (by decide +kernel)
  have he' := u.critical_eq he (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 5 4) (by omega)
  exact ⟨U,V,hp,h',t⟩

open MvPolynomial

theorem input (h : Branch P Q H z 16 3 4 12 4 4 1 4 3 3) :
    ∃ U V : Plane K, ∃ α p q J : K, Pair U V α p q J ∧ Upper U V 5 := by
  obtain ⟨c,hc,hcol⟩ := h.col_shape rfl
  have hn : col H ≠ 0 := profile_ne h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by decide) h.base_ne
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  have hP : Bound (mixed 4 1) P 12 := h.leading_left.bound
  have hQ : Bound (mixed 4 1) Q 16 := h.leading_right.bound
  let F := centerFace (mixed 4 1) 12 1 (z^4) P
  let G := centerFace (mixed 4 1) 16 1 (z^4) Q
  have hchart : Chart F G 3 4 4 3 3 := by
    obtain ⟨J,hJ,hj⟩ := h.minimal.keller
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
      starts_reindex hP hp hf hn h.col_order,starts_reindex hQ hq hg hn h.col_order,
      _,mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by decide : (1:ℤ) ≠ 0))) hJ,?_⟩
    exact centerFace_source (column_source hP hQ hj) (z^4)
  obtain ⟨U,V,path,h',t⟩ := terminal hchart
  have hm : (col H).comp (Polynomial.X+Polynomial.C (z^4)) =
      Polynomial.C c * mother (z^4) := by
    rw [hcol,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.mul_comp,Polynomial.pow_comp,
      Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,add_sub_cancel_right,mother]
    ring
  obtain ⟨J,hJ,hj⟩ := h'.equation
  refine ⟨U,V,z^4,p*c^3,q*c^4,J,
    ⟨pow_ne_zero _ h.root_ne,mul_ne_zero hp (pow_ne_zero _ hc),mul_ne_zero hq (pow_ne_zero _ hc),
      hJ,?_,?_,hj,t.first,t.second⟩,?_⟩
  · rw [path.border_eq.1,centerFace_border hP hf,hm,mul_pow,map_mul,map_pow,mul_assoc]
  · rw [path.border_eq.2,centerFace_border hQ hg,hm,mul_pow,map_mul,map_pow,mul_assoc]
  · have hu := centerFace_column hP (by decide) (z^4)
    have hv := centerFace_column hQ (by decide) (z^4)
    rw [h.degrees.left] at hu
    rw [h.degrees.right] at hv
    exact path.bounds (by intro n _ hn; rw [dir_zero,dir_one]; omega) hu hv

end J2.Triple
