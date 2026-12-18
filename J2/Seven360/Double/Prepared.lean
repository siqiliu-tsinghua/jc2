module

public import J2.Seven360.Double.Clear

/-! # Center, exterior width and finite data in a single coordinate system -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open RationalMinors

variable {W : ℕ → K[X]}

structure Prepared (U V : Plane K) (f M : K[X]) (J z w : K)
    (s : Finset K) (A D : K[X]) (L W : ℕ → K[X]) : Prop where
  sites : Sites 20 U V f J {z,w} M
  distinct : z ≠ w
  tw : s.card = 2
  off : 0 ∉ s
  top : (slice U 40).natDegree = 48
  height : Bound (axis 1) U 40
  width : Bound (dir 1 (-1)) U 8
  nonzero : A ≠ 0
  rows : Rows U V 40 6 A L
  finite : FiniteRows D s W
  agree : ∀ j ≤ 12, L j*D = W j*(A*slice U 40)
  vanish : L 0 = 0
  first : ∃ c : K, c ≠ 0 ∧ L 1*nodes s = C c*X^4*(A*slice U 40)

omit [CharZero K] [IsAlgClosed K] in
theorem pure_rows (hp : Bound (axis 1) P 40) (hn : slice P 40 ≠ 0) (Q : Plane K) :
    ∃ A L, A ≠ 0 ∧ Rows P Q 40 6 A L ∧ ∃ n, A = slice P 40^n := by
  have ht (j : ℕ) : ∃ n R, Fraction P (y K^j*Q) 40 (slice P 40^n) R := by
    obtain ⟨_,hq⟩ := bound_exists (y K^j*Q) (axis 1)
    exact fraction hp (by decide) hq
  choose n R hR using ht
  let l := (Finset.range 13).sup n
  let T (j : ℕ) := along (slice P 40^(l-n j))*R j
  refine ⟨slice P 40^l,fun j => slice (T j) 39,pow_ne_zero _ hn,?_,l,rfl⟩
  intro j hj
  have hle : n j ≤ l := Finset.le_sup (f := n) (Finset.mem_range.mpr (by omega))
  obtain ⟨L,he⟩ := (hR j).data
  refine ⟨T j,⟨((along_bound _).mul (hR j).low).mono (by omega),
    along (slice P 40^(l-n j))*L,?_⟩,rfl⟩
  conv_lhs => rw [← Nat.sub_add_cancel hle,pow_add,map_mul,mul_assoc,he]
  unfold T
  ring

theorem prepared (h : Sites 20 P Q f J {z,w} M) (hw : z ≠ w) (ht : (slice P 40).natDegree = 48)
    (hy : Bound (axis 1) P 40) (hs : s.card = 2) (h₀ : 0 ∉ s)
    (ha : A ≠ 0) (hr : Rows P Q 40 6 A L') (hg : (slice P 39).natDegree ≤ 47)
    (hd : FiniteRows D s W) (he : ∀ j ≤ 12, L' j*D = W j*(A*slice P 40))
    (hv : L' 0 = 0) (hc : a ≠ 0) (hf : L' 1*nodes s = C a*X^4*(A*slice P 40)) :
    Prepared P Q f M J z w s A D L' W := by
  have hn : slice P 40 ≠ 0 := fun he => by simp [he] at ht
  obtain ⟨R,hR,hR'⟩ := hr 1 (by decide)
  have hb : Below P Q 40 1 := by
    apply Below.of_monomials
    intro i hi
    rw [show i = 0 by omega]
    obtain ⟨T,hT,hT'⟩ := hr 0 (by decide)
    exact ⟨A,T,ha,hT,hT'.trans hv⟩
  have hh := mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 4 (X_ne_zero (R := K)))
  have hf' := left_ne_zero_of_mul (hf.trans_ne (mul_ne_zero hh (mul_ne_zero ha hn)))
  have he' := congrArg natDegree hf
  rw [natDegree_mul hf' (nodes_monic s).ne_zero,nodes_degree,hs,
    natDegree_mul hh (mul_ne_zero ha hn),natDegree_C_mul hc,natDegree_X_pow,
    natDegree_mul ha hn,ht] at he'
  have hW : (slice R 39).coeff (A.natDegree+50) ≠ 0 := by
    rw [show 39 = 40-1 by decide,hR',show A.natDegree+50 = (L' 1).natDegree by omega,
      coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf'
  exact ⟨h,hw,hs,h₀,ht,hy,width hR hb hy ht hg hW h.toFace,ha,hr,hd,he,hv,a,hc,hf⟩

end Double

end J2.Seven360
