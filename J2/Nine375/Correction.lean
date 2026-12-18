module

public import J2.Poles.Face
public import J2.Twin.Rows
public import J2.Univariate.Orders
public import J2.Local.Corrections

/-! # Cancelling the third and sixth rows before the first nonzero source -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

def delta (P Q : Plane K) (a b : K) :=
  Q^4-P^5-MvPolynomial.C a*(x K^3*(P^1*Q^3))-MvPolynomial.C b*(x K^6*(P^2*Q^2))

omit [IsAlgClosed K] [CharZero K] in
theorem delta_jac (h : Face 4 5 3 19 9 P Q f J) (a b : K) :
    ∃ T, localJac 12 60 P (delta P Q a b) = x K^8*T ∧ border T = 4*C J*f^15 := by
  have he : localJac 12 15 P Q = MvPolynomial.C J*x K^8 := h.equation
  have h₀ : localJac 12 60 P (Q^4) = 4*Q^3*localJac 12 15 P Q := by
    simpa using localJac_pow 12 15 P Q 4
  have h₁ : localJac 12 60 P (P^5) = 0 := by
    have hp : localJac 12 12 P P = 0 := by unfold localJac; ring
    simpa [hp] using localJac_pow 12 12 P P 5
  have h₃ := localJac_correction (E := 12) (F := 15) (i := 1) (j := 3)
    (B := 57) (by decide) (by decide : (57:ℤ) ≤ 60) P Q a
  have h₆ := localJac_correction (E := 12) (F := 15) (i := 2) (j := 2)
    (B := 54) (by decide) (by decide : (54:ℤ) ≤ 60) P Q b
  norm_num [map_ofNat] at h₃ h₆
  refine ⟨(4*Q^3-MvPolynomial.C a*x K^3*P*(3*Q^2)-
    MvPolynomial.C b*x K^6*P^2*(2*Q))*MvPolynomial.C J,?_,?_⟩
  · rw [delta,localJac_sub,localJac_sub,localJac_sub,h₀,h₁,pow_one,h₃,h₆,he]
    ring
  simp [h.second,map_ofNat]
  ring

omit [IsAlgClosed K] in
theorem advance {m n : ℕ} (h : Face 4 5 3 19 9 P Q f J) (hz : f.rootMultiplicity 0 = 1)
    (hj : x K^8 ∣ localJac 12 60 P R) (hr : x K^m ∣ R) (hm : m ≤ n) (hn : n ≤ 8)
    (hs : ∀ i : ℕ, m ≤ i → i < n → ¬ 3 ∣ i) : x K^n ∣ R := by
  refine dvd_raise hr hm ?_
  intro i hi hi' h₀ hx
  have ht := localJac_relation h₀ hj (by omega)
  rw [h.first] at ht
  have hh := ht.orders (by decide) (pow_ne_zero _ h.monic.ne_zero) hx
    (by rw [natDegree_pow,h.degree]; decide) 0
  rw [order_pow h.monic.ne_zero,hz] at hh
  exact hs i hi hi' (by omega)

omit [IsAlgClosed K] in
theorem adjust {d n : ℕ} (h : Face 4 5 3 19 9 P Q f J)
    (hj : x K^8 ∣ localJac 12 60 P R) (hr : x K^d ∣ R) (hd : d < 8)
    (hn : 60 = d+n*3) (hg : border G = f^n) :
    ∃ a : K, x K^(d+1) ∣ R-MvPolynomial.C a*(x K^d*G) := by
  have ht := localJac_relation hr hj hd
  rw [h.first] at ht
  have hh : RowRel 12 3 (f^4) f := by
    unfold RowRel
    norm_num [derivative_pow,map_ofNat]
    ring
  have hu : RowRel 12 (60-d) (f^4) (f^n) := by
    rw [show (60:ℤ)-d = n*3 by omega]
    exact hh.pow n
  obtain ⟨a,ha⟩ : ∃ a : K, coeffX R d = C a*f^n := by
    by_cases hz : coeffX R d = 0
    · exact ⟨0,by simp [hz]⟩
    obtain ⟨a,_,ha⟩ := ht.unique hu (by decide) (pow_ne_zero _ h.monic.ne_zero) hz
      (pow_ne_zero _ h.monic.ne_zero)
    exact ⟨a,ha⟩
  refine ⟨a,?_⟩
  rw [mul_left_comm (MvPolynomial.C a)]
  apply dvd_succ_of_coeffX (dvd_sub hr (dvd_mul_right _ _))
  rw [coeffX_sub,coeffX_of_pad,map_mul,border_C,hg,ha,sub_self]

omit [IsAlgClosed K] in
theorem correction (h : Face 4 5 3 19 9 P Q f J) (hz : f.rootMultiplicity 0 = 1) :
    ∃ a b : K, ∃ T, delta P Q a b = x K^8*T ∧
      12*f^4*derivative (border T)-52*border T*derivative (f^4) = 4*C J*f^15 := by
  have hj (a b : K) : x K^8 ∣ localJac 12 60 P (delta P Q a b) := by
    obtain ⟨M,hM,_⟩ := delta_jac h a b
    exact ⟨M,hM⟩
  have h₁ : x K^1 ∣ delta P Q 0 0 := by
    rw [pow_one]
    apply x_dvd
    simp [delta,h.first,h.second,← pow_mul]
  have h₃ := advance h hz (hj 0 0) h₁ (by decide : 1 ≤ 3) (by decide) (by intros; omega)
  obtain ⟨a,ha⟩ := adjust (G := P^1*Q^3) (n := 19) h (hj 0 0) h₃ (by decide)
    rfl (by rw [map_mul,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul,← pow_add])
  have h₄ : x K^4 ∣ delta P Q a 0 := by simpa [delta] using ha
  have h₆ := advance h hz (hj a 0) h₄ (by decide : 4 ≤ 6) (by decide) (by intros; omega)
  obtain ⟨b,hb⟩ := adjust (G := P^2*Q^2) (n := 18) h (hj a 0) h₆ (by decide)
    rfl (by rw [map_mul,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul,← pow_add])
  have h₇ : x K^7 ∣ delta P Q a b := by simpa [delta] using hb
  have h₈ := advance h hz (hj a b) h₇ (by decide : 7 ≤ 8) le_rfl (by intros; omega)
  obtain ⟨T,hT⟩ := h₈
  refine ⟨a,b,T,hT,?_⟩
  obtain ⟨M,hM,he⟩ := delta_jac h a b
  have hh := localJac_row 12 60 P (show x K^8 ∣ delta P Q a b from ⟨_,hT⟩)
  rw [hM,hT,coeffX_of_pad,coeffX_of_pad,he,h.first] at hh
  norm_num at hh
  exact hh.symm

end J2.Nine375
