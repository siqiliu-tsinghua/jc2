module

public import J2.Residue.Lead

/-!
# Lifting a square up to half of the source order

Write P=S²+X^j A. The coefficient of X^(2j) in Q²−P³, divided
by f² at X=0, is congruent to −3 A(0,Y)²/4 modulo f.
Squarefreeness then permits another step whenever 2j < N.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double

variable {K : Type*} [Field K] [CharZero K] {P Q Z S A : Plane K}
  {f : Polynomial K} {j N : ℕ}

structure Square (P Q : Plane K) (f : Polynomial K) : Prop where
  sep : f.Separable
  first : border P = f^2
  second : border Q = f^3

theorem second (h : Square P Q f) (hj : 0 < j) (hs : border S = f)
    (he : P = S^2+x K^j*A) (hz : Q^2-P^3 = (x K^j)^2*Z) :
    ∃ D : Plane K, Q-P*S = x K^j*D ∧ 2*border D = f*border A ∧
      ∃ U : Polynomial K, 4*border Z = f^2*(4*f*U-3*border A^2) := by
  have h₀ : border (Q+S^3) ≠ 0 := by
    rw [map_add,map_pow,hs,h.second,← two_mul]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.sep.ne_zero)
  have hd : x K^j ∣ (Q+S^3)*(Q-S^3) := by
    refine ⟨x K^j*Z+A*(P^2+P*S^2+S^4),?_⟩
    linear_combination hz + (P^2+P*S^2+S^4)*he
  obtain ⟨B,hB⟩ := x_pow_cancel h₀ hd
  have hQ : Q = S^3+x K^j*B := by linear_combination hB
  have hl : S^3*(2*B-3*S*A) = x K^j*(Z-B^2+3*S^2*A^2+x K^j*A^3) := by
    apply mul_left_cancel₀ (pow_ne_zero j (X_ne_zero 0 : x K ≠ 0))
    rw [he,hQ] at hz
    linear_combination hz
  obtain ⟨U,hU⟩ := x_pow_cancel (P := S^3) (Q := 2*B-3*S*A)
    (by rw [map_pow,hs]; exact pow_ne_zero _ h.sep.ne_zero) (Dvd.intro _ hl.symm)
  rw [hU,mul_left_comm] at hl
  have hZ := mul_left_cancel₀ (pow_ne_zero j (X_ne_zero 0 : x K ≠ 0)) hl
  have hu := congrArg border hU
  have ht := congrArg border hZ
  simp only [map_mul,map_sub,map_pow,map_add,map_ofNat,hs,border_x,zero_pow hj.ne',
    zero_mul,add_zero] at hu ht
  refine ⟨B-S*A,by rw [he,hQ]; ring,?_,border U,?_⟩
  · rw [map_sub,map_mul,hs]
    linear_combination hu
  · linear_combination -4*ht + (2*border B+3*f*border A)*hu

theorem improve (h : Square P Q f) (hj : 0 < j) (hlt : 2*j < N)
    (hs : border S = f) (he : P = S^2+x K^j*A) (hz : Q^2-P^3 = x K^N*Z) :
    ∃ S' A' : Plane K, border S' = f ∧ P = S'^2+x K^(j+1)*A' := by
  have ht : Q^2-P^3 = (x K^j)^2*(x K^(N-2*j)*Z) := by
    rw [hz,← pow_mul,← mul_assoc,← pow_add,mul_comm j,Nat.add_sub_cancel' hlt.le]
  obtain ⟨_,_,_,U,hU⟩ := second h hj hs he ht
  rw [map_mul,map_pow,border_x,zero_pow (by omega : N-2*j ≠ 0),zero_mul,mul_zero] at hU
  have hv := (mul_eq_zero.mp hU.symm).resolve_left (pow_ne_zero _ h.sep.ne_zero)
  have hd : f ∣ border A^2 := by
    have he : (3:Polynomial K)*Polynomial.C (4/3:K) = 4 := by
      rw [← map_ofNat (Polynomial.C : K →+* Polynomial K) 3,← map_mul,mul_div_cancel₀ _ (by norm_num),map_ofNat]
    refine ⟨Polynomial.C (4/3:K)*U,?_⟩
    apply mul_left_cancel₀ (by norm_num : (3:Polynomial K) ≠ 0)
    linear_combination -hv - f*U*he
  obtain ⟨g,hg⟩ := h.sep.squarefree.isRadical 2 _ hd
  let V := C (2⁻¹:K) * vertical g
  have hV : 2*border V = g := by
    dsimp only [V]
    rw [map_mul,border_C,border_vertical,← mul_assoc,
      ← map_ofNat (Polynomial.C : K →+* Polynomial K) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  obtain ⟨D,hD⟩ := x_dvd (show border (A-2*S*V-x K^j*V^2) = 0 by
    rw [map_sub,map_sub,map_mul border (x K^j),map_mul,map_mul,map_pow,border_x,zero_pow hj.ne',zero_mul,
      sub_zero,map_ofNat,hs,hg]
    linear_combination -f*hV)
  refine ⟨S+x K^j*V,D,by simp [hj.ne',hs],?_⟩
  rw [he,pow_succ (x K),mul_assoc (x K ^ j) (x K),← hD]
  ring

theorem lift (h : Square P Q f) (hz : Q^2-P^3 = x K^N*Z) (hj : 1 ≤ j) (hl : 2*j ≤ N) :
    ∃ S A : Plane K, border S = f ∧ P = S^2+x K^j*A := by
  induction j,hj using Nat.le_induction with
  | base =>
    obtain ⟨A,hA⟩ := x_dvd (show border (P-(vertical f)^2) = 0 by simp [h.first])
    exact ⟨_,A,border_vertical _,by rw [pow_one]; linear_combination hA⟩
  | succ j hj ih =>
    obtain ⟨S,A,hs,he⟩ := ih (by omega)
    exact improve h hj (by omega) hs he hz

end J2.Double
