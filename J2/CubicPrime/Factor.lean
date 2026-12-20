module

public import J2.PrimeCorner.Reduction
public import J2.Good.OrderPower

/-! # Two linear factors in a prime reduction of the four to three bracket -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

variable {K : Type*} [Field K] {f g l H A B : K[X]} {a b c d : K}
    {p m n w i j u v : ℕ}

local notation "L" => Good.linear

theorem linear_form (hf : f.coeff 0 = 1) (hd : f.natDegree ≤ 1) : f = L (f.coeff 1) := by
  ext i
  match i with
  | 0 => rw [hf,linear_zero]
  | 1 => simp [Good.linear,coeff_one]
  | i+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i+2)]
           simp [Good.linear,coeff_one]

theorem degree_linear (ha : a ≠ 0) : (L a).natDegree = 1 := by
  rw [Good.linear,add_comm,← Polynomial.C_1 (R := K)]
  exact natDegree_linear ha

theorem order_linear (a x : K) : (L a).rootMultiplicity x ≤ 1 := by
  apply (order_le_degree _ x).trans
  by_cases ha : a = 0
  · simp [Good.linear,ha]
  rw [degree_linear ha]

theorem separate (ha : a ≠ b) (x : K) :
    (L a).rootMultiplicity x = 0 ∨ (L b).rootMultiplicity x = 0 := by
  by_contra! hh
  have h₁ := (rootMultiplicity_pos (linear_ne a)).mp (Nat.pos_of_ne_zero hh.1)
  have h₂ := (rootMultiplicity_pos (linear_ne b)).mp (Nat.pos_of_ne_zero hh.2)
  simp only [IsRoot,Good.linear,eval_add,eval_one,eval_mul,eval_C,eval_X] at h₁ h₂
  have hx : x ≠ 0 := by intro hx; simp [hx] at h₁
  exact ha (mul_right_cancel₀ hx (add_left_cancel (h₁.trans h₂.symm)))

variable [Fact (Nat.Prime p)] [CharP K p]

theorem factors [IsAlgClosed K] (h : PrimeCorner.Reduction 4 3 p m n w v f g l)
    (hw : w < p) (hm : 4*m < 2*p) (hn : 3*n < 2*p) :
    ∃ a b : K, f^4 = l*L a^p ∧ g^3 = l*L b^p := by
  have hp := (Fact.out : Nat.Prime p).pos
  obtain ⟨A,ha,hA⟩ := power_quotient (unit_origin_pow h.f0 4) h.l0 p (fun x => by
    rw [order_pow (Good.ne_zero h.f0),← (h.orders hw x).2,← (h.orders hw x).1]
    exact ⟨_,(Nat.mod_add_div _ _).symm⟩)
  obtain ⟨B,hb,hB⟩ := power_quotient (unit_origin_pow h.g0 3) h.l0 p (fun x => by
    rw [order_pow (Good.ne_zero h.g0),← (h.orders hw x).2]
    exact ⟨_,(Nat.mod_add_div _ _).symm⟩)
  have ha' : A.natDegree ≤ 1 := by
    have he := congrArg natDegree hA
    rw [natDegree_pow,natDegree_mul (Good.ne_zero h.l0) (pow_ne_zero _ (Good.ne_zero ha)),
      natDegree_pow] at he
    by_contra! h'
    have ht := Nat.mul_le_mul_left p h'
    have hf := h.df
    omega
  have hb' : B.natDegree ≤ 1 := by
    have he := congrArg natDegree hB
    rw [natDegree_pow,natDegree_mul (Good.ne_zero h.l0) (pow_ne_zero _ (Good.ne_zero hb)),
      natDegree_pow] at he
    by_contra! h'
    have ht := Nat.mul_le_mul_left p h'
    have hg := h.dg
    omega
  exact ⟨_,_,hA.trans (by rw [← linear_form ha ha']),hB.trans (by rw [← linear_form hb hb'])⟩

local notation "Φ" => frobenius K p

/-- A repeated factor of the normalized difference would increase its
own multiplicity under the contraction equation. -/
theorem force_constant (hp : 7 ≤ p) (hH : H.coeff 0 = 1) (hd : 7*H.natDegree ≤ p)
    (he : contract p (H^(p-7)) * (L b).map Φ ^ 2 = H.map Φ) :
    b = 0 ∧ H = 1 := by
  have hn := Good.ne_zero hH
  have hp' : p ≠ 0 := by omega
  by_cases hb : b = 0
  · refine ⟨hb,?_⟩
    have hg : L b = 1 := by simp [hb,Good.linear]
    rw [hg,Polynomial.map_one,one_pow,mul_one] at he
    by_cases h₀ : H.natDegree = 0
    · exact (eq_C_of_natDegree_eq_zero h₀).trans (by rw [hH,map_one])
    have ht := congrArg (fun f : K[X] => f.coeff H.natDegree) he
    rw [coeff_contract hp',coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_pow,mul_comm H.natDegree]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero h₀)),
      coeff_map,coeff_natDegree] at ht
    exact False.elim <| (leadingCoeff_ne_zero.mpr hn) ((map_eq_zero_iff Φ (frobenius K p).injective).mp ht.symm)
  exfalso
  have step (i : ℕ) (hi : L b^(i+1) ∣ H) : L b^(i+2) ∣ H := by
    have ht := natDegree_le_of_dvd hi hn
    rw [natDegree_pow,degree_linear hb,mul_one] at ht
    have hq : L b^(i*p) ∣ H^(p-7) := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd hi (p-7))
      rw [← pow_mul]
      apply pow_dvd_pow
      have ha : p - 7 + 7 = p := by omega
      nlinarith
    obtain ⟨G,hG⟩ := hq
    rw [pow_mul,mul_comm] at hG
    rw [hG,Good.contract_mul_power hp',Polynomial.map_pow,mul_assoc,← pow_add] at he
    rw [← Polynomial.map_dvd_map' Φ,Polynomial.map_pow,← he]
    exact dvd_mul_left ..
  have hdiv (i : ℕ) : L b^(i+1) ∣ H := by
    induction i with
    | zero =>
      rw [← Polynomial.map_dvd_map' Φ,Polynomial.map_pow,← he]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
    | succ i ih => exact step i ih
  have ht := natDegree_le_of_dvd (hdiv H.natDegree) hn
  rw [natDegree_pow,degree_linear hb,mul_one] at ht
  omega

theorem different [IsAlgClosed K] (h : PrimeCorner.Reduction 4 3 p m n w v f g l)
    (hp : 7 ≤ p) (hm : 7*(m/3) ≤ p) (hv : p = 4+v)
    (ha : f^4 = l*L a^p) (hb : g^3 = l*L b^p) : a ≠ b := by
  rintro rfl
  have he : f^4 = g^3 := ha.trans hb.symm
  obtain ⟨H,hH,hf⟩ := power_of_orders h.f0 3 (fun x => by
    have ht := congrArg (fun P : K[X] => P.rootMultiplicity x) he
    rw [order_pow (Good.ne_zero h.f0),order_pow (Good.ne_zero h.g0)] at ht
    omega)
  have hg : g = H^4 := by
    apply Good.pow_injective h.g0 (unit_origin_pow hH 4) (by decide : 0 < 3)
    rw [← he,hf]
    ring
  have hd := h.df
  rw [hf,natDegree_pow] at hd
  have hd' : 7*H.natDegree ≤ p :=
    (Nat.mul_le_mul_left 7 (show H.natDegree ≤ m/3 by omega)).trans hm
  have ht := h.test a hb.symm
  have hpow : (H^3)^(4-1)*(H^4)^v = H^(p-7)*(H^3)^p := by
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  rw [hf,hg,hpow,Good.contract_mul_power (by omega : p ≠ 0),
    Polynomial.map_pow,Polynomial.map_pow] at ht
  have hn := (Polynomial.map_ne_zero_iff (frobenius K p).injective).mpr (Good.ne_zero hH)
  obtain ⟨ha',he'⟩ := force_constant hp hH hd' (b := a) (by
    apply mul_right_cancel₀ (pow_ne_zero 3 hn)
    rw [show H.map Φ * H.map Φ^3 = H.map Φ^4 by ring,← ht]
    ring)
  rw [he',one_pow] at hf hg
  rw [hf,ha',show L (0 : K) = 1 by simp [Good.linear],one_pow,one_pow,mul_one] at ha
  exact h.active.elim (fun hn => hn hf) (fun h => h.elim (fun hn => hn hg) (fun hn => hn ha.symm))

theorem model [IsAlgClosed K] {r s v₀ : ℕ}
    (h : PrimeCorner.Reduction 4 3 p m n w v f g l)
    (hw : w < p) (hm : 4*m < 2*p) (hn : 3*n < 2*p)
    (hp : 7 ≤ p) (hd : 7*(m/3) ≤ p) (hv : p = 4+v)
    (hu : ∀ i j x y : ℕ, x ≤ 1 → y ≤ 1 → x = 0 ∨ y = 0 →
      4*i + p*y = 3*j + p*x → ∃ k, i = u*x+v₀*y+3*k)
    (hh : ∀ a b : K, ∀ H : K[X],
      (L a^u*L b^v₀*H^3)^4 * L b^p = (L a^r*L b^s*H^4)^3 * L a^p) :
    ∃ (a b : K) (H : K[X]), a ≠ b ∧ H.coeff 0 = 1 ∧
      f = L a^u*L b^v₀*H^3 ∧ g = L a^r*L b^s*H^4 ∧ g^3 = l*L b^p := by
  obtain ⟨a,b,hf,hg⟩ := factors h hw hm hn
  have hab := different h hp hd hv hf hg
  have he : f^4*L b^p = g^3*L a^p := by rw [hf,hg]; ring
  have hz := unit_origin_mul (unit_origin_pow (linear_zero a) u) (unit_origin_pow (linear_zero b) v₀)
  obtain ⟨H,hH,hF⟩ := power_quotient h.f0 hz 3 (fun x => by
    have ht := congrArg (fun P : K[X] => P.rootMultiplicity x) he
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Good.ne_zero h.f0))
        (pow_ne_zero _ (linear_ne _))),
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Good.ne_zero h.g0))
        (pow_ne_zero _ (linear_ne _))),
      order_pow (Good.ne_zero h.f0),order_pow (Good.ne_zero h.g0),
      order_pow (linear_ne _),order_pow (linear_ne _)] at ht
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (linear_ne _))
      (pow_ne_zero _ (linear_ne _))),order_pow (linear_ne _),order_pow (linear_ne _)]
    exact hu _ _ _ _ (order_linear _ x) (order_linear _ x) (separate hab x) ht)
  refine ⟨a,b,H,hab,hH,hF,?_,hg⟩
  apply Good.pow_injective h.g0 (unit_origin_mul (unit_origin_mul
    (unit_origin_pow (linear_zero a) r) (unit_origin_pow (linear_zero b) s))
      (unit_origin_pow hH 4)) (by decide : 0 < 3)
  apply mul_right_cancel₀ (pow_ne_zero p (linear_ne a))
  rw [← he,hF,hh]

theorem shrink (h : PrimeCorner.Reduction 4 3 p m n w v f g l) (hb : g^3 = l*L b^p)
    (he : f^3*g^v*(L b^2*H)^p = A*g^p) : contract p A = H.map Φ := by
  have ht := h.test b hb.symm
  have h₀ := (Fact.out : Nat.Prime p).ne_zero
  have hs := congrArg (contract p) he
  rw [Good.contract_mul_power h₀,Good.contract_mul_power h₀,Polynomial.map_mul,
    Polynomial.map_pow,← mul_assoc] at hs
  change contract p (f^3*g^v) * (L b).map Φ^2 = g.map Φ at ht
  rw [ht,mul_comm] at hs
  exact mul_right_cancel₀ ((Polynomial.map_ne_zero_iff (frobenius K p).injective).mpr
    (Good.ne_zero h.g0)) hs.symm

end J2.CubicPrime
