module

public import J2.ThreeEightyFour.FourSpectrum
public import J2.Coefficients.Odd

/-! # The two possible terms in the first odd row of the variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {m i j n p : ℕ}

open CommonRow
variable {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem expansion_odd (e : Expansion 3 4 F) (h : OddGap P n) (g : OddGap Q n)
    (hn : n%2 = 1) :
    coeffX (F 4 P Q) n = 3*border Q^2*coeffX Q n - 4*border P^3*coeffX P n := by
  induction e with
  | base =>
    simp only [coeffX_sub,g.power hn,h.power hn]
    norm_num
  | @sub G u v k _ hk _ α ih =>
    dsimp only
    rw [coeffX_sub,ih,coeffX_scale]
    have hz : coeffX (x K^(k*4)*(P^u*Q^v)) n = 0 := by
      rcases lt_or_ge n (k*4) with hl|hl
      · exact coeffX_vanish (dvd_mul_right _ _) hl
      rw [show n = k*4+(n-k*4) by omega,coeffX_pad]
      exact ((h.pow u).mul (g.pow v)) _ (by omega) (by omega)
    rw [hz,mul_zero,sub_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem expansion_base (e : Expansion 3 4 F) (P Q : Plane K) :
    border (F 4 P Q) = border Q^3-border P^4 := by
  induction e with
  | base => rw [map_sub,map_pow,map_pow]
  | @sub G u v k _ hk _ α ih =>
    simp only [map_sub,ih,map_mul,map_pow,border_x,zero_pow (by omega : k*4 ≠ 0),zero_mul,
      mul_zero,sub_zero]

def swing (A B U V : K[X]) := 12*A*V-16*B*U

omit [CharZero K] [IsAlgClosed K] in
theorem swing_degree {A B U V : K[X]} (ha : A.natDegree = 12) (hb : B.natDegree = 16)
    (hu : U.natDegree ≤ 11)
    (h₀ : (B^3-A^4).natDegree ≤ 30)
    (h₁ : (3*B^2*V-4*A^3*U).natDegree ≤ 29) :
    (swing A B U V).natDegree ≤ 9 := by
  by_cases hz : swing A B U V = 0
  · simp [hz]
  have hh : B^2*swing A B U V = 4*A*(3*B^2*V-4*A^3*U)-16*(B^3-A^4)*U := by
    unfold swing; ring
  have he : (B^2*swing A B U V).natDegree ≤ 41 := by
    rw [hh]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add (show (4:K[X]).natDegree ≤ 0 by simp) ha.le)) h₁)
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (show (16:K[X]).natDegree ≤ 0 by simp) h₀)) hu)
  have hn : B ≠ 0 := fun h => by simp [h] at hb
  rw [natDegree_mul (pow_ne_zero _ hn) hz,natDegree_pow,hb] at he
  omega

theorem small (hp : Table P 3) (hq : Table Q 4) (hd : d ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3)
    (h : OddGap P n) (g : OddGap Q n) (hn : n%2 = 1) :
    (swing (border P) (border Q) (coeffX P n) (coeffX Q n)).natDegree ≤ 9 := by
  obtain ⟨F,e,ht⟩ := cutoff hp hq hd hj
  apply swing_degree hp.monic.border_degree hq.monic.border_degree
    (hp.top.coeffX_le (by decide) (by omega))
  · rw [← expansion_base e,← coeffX_zero]
    exact ht.coeffX_le (by decide) (by decide)
  rw [← expansion_odd e h g hn]
  exact ht.coeffX_le (by decide) (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem sparse_product (hp : Table P i) (hq : Table Q j)
    (he : i+j = 7)
    (hn : n%2 = 1) (hs : n ≤ 11) {l : ℕ} (hl : l ≤ 8) (hw : l = 7 → n < 7) :
    (border P * coeffX Q n).coeff l = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ huv
  rw [Finset.mem_antidiagonal] at huv
  rw [coeffX_coeff,← coeffX_zero,coeffX_coeff]
  by_contra h
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
  have ha := hp.parity 0 _ hu
  have hb := hq.parity n _ hv
  have hc : 4*i ≤ 0+3*u := le_of_not_gt fun h' => hu (hp.low _ _ h')
  have hd : 4*j ≤ n+3*v := le_of_not_gt fun h' => hv (hq.low _ _ h')
  omega

theorem swing_pair (hp : Table P 3) (hq : Table Q 4) (hd : d ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3)
    (h : OddGap P n) (g : OddGap Q n) (hn : n%2 = 1) (hs : n ≤ 11) (hD : J ≠ 0) :
    ∃ k m : K, (n < 7 → m = 0) ∧
    swing (border P) (border Q) (coeffX P n) (coeffX Q n) =
      C J*X^6*(C k*X^3+C m*X) := by
  let T := swing (border P) (border Q) (coeffX P n) (coeffX Q n)
  have ht : T.natDegree ≤ 9 := small hp hq hd hj h g hn
  have hz (l : ℕ) (hl : l ≤ 8) (hw : l = 7 → n < 7) : T.coeff l = 0 := by
    unfold T swing
    rw [mul_assoc,mul_assoc (16:K[X]),← map_ofNat (C : K →+* K[X]) 12,
      ← map_ofNat (C : K →+* K[X]) 16,coeff_sub,coeff_C_mul,coeff_C_mul,
      sparse_product hp hq rfl hn hs hl hw,
      sparse_product hq hp rfl hn hs hl hw]
    simp
  refine ⟨T.coeff 9/J,T.coeff 7/J,fun hl => by rw [hz 7 (by decide) (fun _ => hl),zero_div],?_⟩
  have he : C J*X^6*(C (T.coeff 9/J)*X^3+C (T.coeff 7/J)*X) =
      C (T.coeff 9)*X^9 + C (T.coeff 7)*X^7 := by
    have hv (a : K) : C J*C (a/J) = C a := by rw [← map_mul,mul_div_cancel₀ _ hD]
    linear_combination X^9*hv (T.coeff 9)+X^7*hv (T.coeff 7)
  rw [he]
  change T = _
  ext j
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]
  split_ifs with h₁ h₂ h₃
  · omega
  · simp [h₁]
  · simp [h₃]
  by_cases hm : j ≤ 8
  · simp [hz j hm (by omega)]
  simp [coeff_eq_zero_of_natDegree_lt (show T.natDegree < j by omega)]

end J2.ThreeEightyFour.FourOrbit
