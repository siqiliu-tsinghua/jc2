module

public import J2.ThreeEightyFour.AtlasTwoEnds
import J2.Twisted.Raw
import J2.GD.Orders

/-! # The exact heads of the quartic and quintic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}


def basePair (z : K) := X*(X+C z)
def baseTriple (z v : K) := basePair z*(X+C (z-v))

theorem pair_ne (z : K) : basePair z ≠ 0 := mul_ne_zero X_ne_zero (X_add_C_ne_zero _)

theorem triple_ne (z v : K) : baseTriple z v ≠ 0 :=
  mul_ne_zero (pair_ne _) (X_add_C_ne_zero _)

theorem pair_deg (z : K) : (basePair z).natDegree = 2 := by
  rw [basePair,natDegree_mul X_ne_zero (X_add_C_ne_zero _),natDegree_X,natDegree_X_add_C]

theorem Reduced.m_head (h : Reduced P Q S I M D N F z v d e) : border M = baseTriple z v ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero)
  rw [h.data.border_m,bud_eq,twig,baseTriple,basePair]
  ring

theorem Reduced.f_nz [CharZero K] (h : Reduced P Q S I M D N F z v d e) : border F ≠ 0 := by
  intro hz
  exact h.far_nonzero (by rw [hz,eval_zero])

theorem Reduced.f_at_axis [CharZero K] (h : Reduced P Q S I M D N F z v d e) : (border F).eval (-z) = 0 := by
  obtain ⟨T,p⟩ := h.near
  have hh := p.chart.order h.f_nz (h.axial_f p)
  rw [axisFour,inward_one] at hh
  exact (rootMultiplicity_pos h.f_nz).mp (by omega)

theorem square_part [IsAlgClosed K] (hf : f ≠ 0) (hg : g ≠ 0)
    (he : L^2 = f*g^2) : ∃ p : K[X], f = p^2 ∧ L = g*p := by
  have hn : L^2 ≠ 0 := he.trans_ne (mul_ne_zero hf (pow_ne_zero _ hg))
  have hl : L ≠ 0 := fun hz => hn (by rw [hz]; simp)
  have hd : g ∣ L := by
    apply GD.dvd_of_orders hg
    intro t
    have hh := congrArg (rootMultiplicity t) he
    rw [order_pow hl,rootMultiplicity_mul (he.symm.trans_ne hn),order_pow hg] at hh
    omega
  obtain ⟨p,hp⟩ := hd
  refine ⟨p,?_,hp⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hg)
  rw [← he,hp,mul_pow,mul_comm]

theorem two_zeros (hz : z ≠ 0) (hf : f ≠ 0) (hd : f.natDegree ≤ 2)
    (h₀ : f.eval 0 = 0) (h₁ : f.eval (-z) = 0) :
    ∃ k : K, k ≠ 0 ∧ f = C k*basePair z := by
  have hh := isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (neg_ne_zero.mpr hz))))
  have hm := hh.mul_dvd (dvd_iff_isRoot.mpr (show f.IsRoot 0 from h₀))
    (dvd_iff_isRoot.mpr (show f.IsRoot (-z) from h₁))
  rw [map_zero,sub_zero,map_neg,sub_neg_eq_add] at hm
  exact Twisted.scalar_of_dvd hf hm (by rw [pair_deg]; exact hd)

theorem Reduced.heads [CharZero K] [IsAlgClosed K] (h : Reduced P Q S I M D N F z v d e) :
    ∃ k : K, k ≠ 0 ∧ border F = (C k*basePair z)^2 ∧
      border N = baseTriple z v*(C k*basePair z) := by
  have he := h.border_det
  rw [h.m_head] at he
  obtain ⟨f,hf,hg⟩ := square_part h.f_nz (triple_ne _ _) he
  have ht : (border F).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,border_coeff]
    by_contra hn
    have hh := h.f_order _ (MvPolynomial.mem_support_iff.mpr hn)
    simp [wt_idx] at hh
  have hn : f ≠ 0 := by
    intro hz
    exact h.f_nz (by rw [hf,hz]; simp)
  have hd : (border F).natDegree ≤ 4 := border_degree h.f_size
  have hx := h.f_at_axis
  rw [hf,natDegree_pow] at hd
  rw [hf,eval_pow] at ht hx
  obtain ⟨k,hk,rfl⟩ := two_zeros h.data.raw.zn hn (by omega)
    (eq_zero_of_pow_eq_zero ht) (eq_zero_of_pow_eq_zero hx)
  exact ⟨k,hk,hf,hg⟩

end J2.ThreeEightyFour.Atlas
