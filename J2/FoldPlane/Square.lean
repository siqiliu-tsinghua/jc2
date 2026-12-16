module

public import J2.FoldPlane.Source
public import J2.Double.Square
public import J2.Residue.Piece

/-! # The common square root through order two and the two regular remainders -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}

theorem strip (h₀ : (border A).eval 0 ≠ 0) (he : x K^3 ∣ y K^6*W-A^2*D) :
    ∃ M, x K^3 ∣ W-A^2*M := by
  have hp : IsCoprime Polynomial.X (border A) := by
    simpa using coprime_linear h₀
  obtain ⟨u,v,hv⟩ := (show IsCoprime (Polynomial.X^6) ((border A)^2) from hp.pow)
  let R := vertical u*y K^6+vertical v*A^2
  have hh : border (1-R) = 0 := by
    rw [map_sub,map_one]
    simp only [R,map_add,map_mul,border_vertical,border_y,map_pow,hv,sub_self]
  obtain ⟨T,hT⟩ := x_dvd hh
  have h₁ : x K^3 ∣ R*W-A^2*(vertical u*D+vertical v*W) := by
    convert he.mul_left (vertical u) using 1
    unfold R
    ring
  have h₂ : x K^3 ∣ (1-R)^3*W := dvd_mul_of_dvd_left
    (by rw [hT,mul_pow]; exact dvd_mul_right _ _) _
  let c := 3-3*R+R^2
  refine ⟨c*(vertical u*D+vertical v*W),?_⟩
  convert (h₁.mul_left c).add h₂ using 1
  unfold c
  ring

variable [CharZero K]

structure Expansion (P Q W A B N : Plane K) (J : K) : Prop where
  first : P = A^2+x K^3*B
  second : 2*Q = 2*A^3+3*x K^3*A*B+x K^6*N
  full : 4*C J*y K^6*W = A^2*(4*A*N-3*B^2) +
    x K^3*(6*A*B*N-4*B^3)+x K^6*N^2

theorem Source.expand (h : Source P Q W J) (hs : Double.Square P Q H)
    (ha : border A = H) (hb : P = A^2+x K^3*B) :
    ∃ N, Expansion P Q W A B N J := by
  have hw : Q^2-P^3 = x K^6*(C J*y K^6*W) := by
    rw [← FiveTable.defect,h.relation,diag]
    ring
  have hu : border (2*Q+3*A*P-A^3) ≠ 0 := by
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,hs.first,hs.second,ha]
    rw [show 2*H^3+3*H*H^2-H^3 = 4*H^3 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs.sep.ne_zero)
  have he : x K^6 ∣ (2*Q+3*A*P-A^3)*(2*Q-2*A^3-3*x K^3*A*B) := by
    refine ⟨4*C J*y K^6*W+B^2*(4*P-A^2),?_⟩
    rw [hb] at hw ⊢
    linear_combination 4*hw
  obtain ⟨N,hn⟩ := x_pow_cancel hu he
  have hq : 2*Q = 2*A^3+3*x K^3*A*B+x K^6*N := by linear_combination hn
  refine ⟨N,hb,hq,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 6 (X_ne_zero 0 : x K ≠ 0))
  rw [hb] at hw
  linear_combination -4*hw+(2*Q+(2*A^3+3*x K^3*A*B+x K^6*N))*hq

theorem Source.root (h : Source P Q W J) (hs : Double.Square P Q H) :
    ∃ A B N, border A = H ∧ Bound (axis 0) A 2 ∧ Expansion P Q W A B N J := by
  have hw : Q^2-P^3 = x K^6*(C J*y K^6*W) := by
    rw [← FiveTable.defect,h.relation,diag]
    ring
  obtain ⟨U,V,hu,hv⟩ := Double.lift hs hw (j := 3) (by decide) (by decide)
  obtain ⟨A,D,ha,hd⟩ := cut_x U 3
  rw [ha,map_add,map_mul,map_pow,border_x] at hu
  simp at hu
  let B := V+2*A*D+x K^3*D^2
  have hb : P = A^2+x K^3*B := by rw [hv,ha]; unfold B; ring
  obtain ⟨N,hN⟩ := h.expand hs hu hb
  exact ⟨A,B,N,hu,hd,hN⟩

theorem Expansion.quotient (h : Expansion P Q W A B N J) (hj : J ≠ 0)
    (ha : (border A).eval 0 ≠ 0) (hn : border A ≠ 0) :
    ∃ M, x K^3 ∣ W-A^2*M ∧ x K^3 ∣ 4*C J*y K^6*M-(4*A*N-3*B^2) := by
  let T := 4*A*N-3*B^2
  have he : x K^3 ∣ 4*C J*y K^6*W-A^2*T := by
    refine ⟨6*A*B*N-4*B^3+x K^3*N^2,?_⟩
    unfold T
    linear_combination h.full
  have hc : border (4*C J) ≠ 0 := by rw [map_mul,map_ofNat,border_C]; simp [hj]
  have hd : x K^3 ∣ y K^6*W-A^2*(C (4*J)⁻¹*T) := by
    apply x_pow_cancel hc
    convert he using 1
    rw [show (4:Plane K)*C J = C (4*J) by rw [map_mul,map_ofNat],mul_sub,
      mul_left_comm _ (A^2),← mul_assoc _ (C (4*J)⁻¹),← map_mul,
      mul_inv_cancel₀ (by simp [hj]),map_one,one_mul]
    ring
  obtain ⟨M,hm⟩ := strip ha hd
  refine ⟨M,hm,?_⟩
  apply x_pow_cancel (P := A^2) (by rw [map_pow]; exact pow_ne_zero _ hn)
  convert he.sub (hm.mul_left (4*C J*y K^6)) using 1
  unfold T
  ring

end J2.FoldPlane
