module

public import J2.Good.Specialize

/-! # Nonvanishing at a prime equal to the degree of a product -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {p m a b : ℕ} {f g : Polynomial K}

/-- A nonconstant polynomial of degree at most p with vanishing
derivative in characteristic p has a single root of order p. -/
theorem prime_order [IsAlgClosed K] [CharP K p] (hf : f.coeff 0 = 1)
    (hne : f ≠ 1) (hd : f.natDegree ≤ p) (he : derivative f = 0) :
    ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = p := by
  obtain ⟨z,hz,hr⟩ := get_root hf hne
  have hc := orders p 1 0 (ne_zero hf) one_ne_zero (by simp [he]) z
  rw [one_mul,Nat.zero_mul,Nat.zero_mod] at hc
  exact ⟨z,hz,le_antisymm ((order_le_degree ..).trans hd)
    (Nat.le_of_dvd hr (Nat.dvd_of_mod_eq_zero hc))⟩

theorem prime_product [IsAlgClosed K] [CharP K p]
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (hs : f ≠ 1 ∨ g ≠ 1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hd : f.natDegree ≤ a) (hd' : g.natDegree ≤ b) (hp : a+m*b = p)
    (he : derivative (f*g^m) = 0) : f.coeff 1 ≠ 0 := by
  have hn := mul_ne_zero (ne_zero hf) (pow_ne_zero m (ne_zero hg))
  have hdg : (f*g^m).natDegree = f.natDegree+m*g.natDegree := by
    rw [natDegree_mul (ne_zero hf) (pow_ne_zero _ (ne_zero hg)),natDegree_pow]
  have h0 : (f*g^m).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,eval_pow,← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero,hf,hg,one_pow,mul_one]
  have hh : f*g^m ≠ 1 := by
    intro h
    rw [h,natDegree_one] at hdg
    have h₁ : f.natDegree = 0 := by omega
    have h₂ : g.natDegree = 0 := by
      by_contra hne
      have := Nat.mul_pos hm (show 0 < g.natDegree by omega)
      omega
    exact hs.elim (fun ht => ht (by rw [eq_C_of_natDegree_eq_zero h₁,hf,map_one]))
      (fun ht => ht (by rw [eq_C_of_natDegree_eq_zero h₂,hg,map_one]))
  obtain ⟨z,hz,ho⟩ := prime_order (p := p) h0 hh (by
    rw [hdg,← hp]; exact Nat.add_le_add hd (Nat.mul_le_mul_left _ hd')) he
  rw [rootMultiplicity_mul hn,order_pow (ne_zero hg)] at ho
  have h₃ := Nat.mul_le_mul_left m ((order_le_degree g z).trans hd')
  have h₄ := order_le_degree f z
  obtain ⟨c,hc,hf'⟩ := full_multiplicity (z := z) (ne_zero hf) (show f.natDegree = a by omega) (by omega)
  have hcast : (a:K) ≠ 0 := natCast_nonzero (p := p) ha (by have := Nat.mul_pos hm hb; omega)
  have hdv : (derivative f).eval 0 ≠ 0 := by
    rw [hf',derivative_C_mul,derivative_pow,derivative_X_sub_C]
    simp [hc,hz,hcast]
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hdv
  simpa using hdv

variable {A : ValuationSubring K} {F G : Polynomial A} {d : K} {E : Type*} [Field E]

theorem prime_product_reduce [CharP E p] (φ : A →+* E)
    (hg : g.coeff 0 = 1) (hF : F.map A.subtype = dilate d f) (hG : G.map A.subtype = dilate d g)
    (he : X*(derivative f*g+(m:Polynomial K)*f*derivative g) = (p:Polynomial K)*(f*g-1)) :
    derivative (F.map φ*(G.map φ)^m) = 0 := by
  have ht : X*(derivative F*G+(m:Polynomial A)*F*derivative G) = (p:Polynomial A)*(F*G-1) := by
    apply Polynomial.map_injective A.subtype A.subtype_injective
    simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_natCast,map_X,
      Polynomial.map_sub,Polynomial.map_one,← derivative_map,hF,hG,derivative_dilate]
    have hx := congrArg (dilate d) he
    simp only [map_mul,map_add,map_natCast,map_sub,map_one,dilate_X] at hx
    linear_combination hx
  have hh := congrArg (Polynomial.map φ) ht
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_natCast,map_X,
    Polynomial.map_sub,Polynomial.map_one,← derivative_map] at hh
  rw [← C_eq_natCast p,CharP.cast_eq_zero E p,map_zero,zero_mul] at hh
  have h₁ := (mul_eq_zero.mp hh).resolve_left X_ne_zero
  apply mul_left_cancel₀ (ne_zero (f := G.map φ) (by
    rw [coeff_map]
    have hx : G.coeff 0 = 1 := by
      apply A.subtype_injective
      rw [← coeff_map,hG,coeff_dilate,hg,pow_zero,one_mul,map_one]
    rw [hx,map_one]))
  rw [derivative_mul,mul_add,← mul_assoc _ (F.map φ),mul_comm (G.map φ) (F.map φ),
    mul_assoc (F.map φ),scaled_derivative_pow]
  linear_combination (G.map φ)^m*h₁

/-- Common weighted normalization preserves at least one positive
coefficient. Reduction of the Euler equation therefore detects the
first coefficient of f without any assumptions on the residue field. -/
theorem prime_coefficient [CharZero K] [IsAlgClosed K] (hp : p.Prime)
    (hm : 0 < m) (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (ha : 0 < f.natDegree) (hb : 0 < g.natDegree)
    (hd : f.natDegree+m*g.natDegree = p)
    (he : X*(derivative f*g+(m:Polynomial K)*f*derivative g) = (p:Polynomial K)*(f*g-1)) :
    f.coeff 1 ≠ 0 := by
  obtain ⟨A,hA⟩ := over_prime K hp
  let S := AlgebraicClosure (ResidueField A)
  let φ := (algebraMap (ResidueField A) S).comp (residue A)
  let L : Fin 2 → Polynomial K := ![f,g]
  have h₀ (i : Fin 2) : (L i).coeff 0 = 1 := by fin_cases i; exact hf; exact hg
  have h₁ (i : Fin 2) : (L i).natDegree ≤ p := by
    have := Nat.le_mul_of_pos_left g.natDegree hm
    fin_cases i
    · exact show f.natDegree ≤ p by omega
    exact show g.natDegree ≤ p by omega
  obtain ⟨d,W,_,hW,i,j,hj,hu⟩ := integral_family A L h₁ h₀ ⟨0,ha.ne'⟩
  have h₂ (i : Fin 2) : ((W i).map φ).coeff 0 = 1 := by
    have h : (W i).coeff 0 = 1 := by
      apply A.subtype_injective
      rw [← coeff_map,hW,coeff_dilate,h₀,pow_zero,one_mul,map_one]
    rw [coeff_map,h,map_one]
  have hs : (W 0).map φ ≠ 1 ∨ (W 1).map φ ≠ 1 := by
    by_contra! h
    have hx : (W i).map φ = 1 := by fin_cases i; exact h.1; exact h.2
    have hh := congrArg (fun P => coeff P j) hx
    simp [hu,coeff_one,hj] at hh
  have hh := prime_product (h₂ 0) (h₂ 1) hs hm ha hb
    (degree_reduce φ (hW 0)) (degree_reduce φ (hW 1)) hd
    (prime_product_reduce φ hg (hW 0) (hW 1) he)
  intro hz
  have hx : (W 0).coeff 1 = 0 := by
    apply A.subtype_injective
    rw [← coeff_map,hW,coeff_dilate,show L 0 = f from rfl,hz,zero_mul,map_zero]
  exact hh (by rw [coeff_map,hx,map_zero])

end J2.Good
