module

public import J2.Octuple380.Special

/-! # The reduced Euler equation on the locus of exact powers -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD
local notation "δ" => GD.radial
local notation "Φ" => frobenius K 7

theorem coeffProduct (f g : K[X]) (n : ℕ) :
    (f*g).coeff n = ∑ i ∈ Finset.range (n+1), f.coeff i*g.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => f.coeff i*g.coeff j)]

theorem seventh_degree (h : f.natDegree < 7*(n+1)) :
    (contract 7 f).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_contract (by decide : 7 ≠ 0),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem normalized (h : f.coeff 0 = 1) (hd : f.natDegree ≤ 0) : f = 1 := by
  rw [eq_C_of_natDegree_eq_zero (p := f) (by omega),h,map_one]

theorem seventh_one (h : f.coeff 0 = 1) (hd : f.natDegree < 7) :
    contract 7 f = 1 :=
  normalized (by rw [coeff_contract (by decide : 7 ≠ 0),zero_mul,h]) (seventh_degree hd)

theorem common_base (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (he : f^5 = g^3) :
    ∃ A : K[X], A.coeff 0 = 1 ∧ f = A^3 ∧ g = A^5 := by
  obtain ⟨A,hA⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 3 ≠ 0)).mp (show g^3 ∣ (f^2)^3 by
      rw [← he,← pow_mul]; exact pow_dvd_pow f (by decide))
  have h₀ : A.coeff 0 = 1 := by
    have hh := congrArg (fun p : K[X] => p.coeff 0) hA
    simpa [sq,hf,hg] using hh.symm
  have h₃ : f = A^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (ne_zero hg))
    rw [← mul_pow,← hA,← he]
    ring
  have ha := ne_zero h₀
  refine ⟨A,h₀,h₃,mul_right_cancel₀ ha ?_⟩
  rw [← hA,h₃]
  ring

variable [CharP K 7]

def reduced (D V B : K[X]) : Prop :=
  (3*V+δ V)*D-3*(δ D*V) = 3*(B*D^2)

theorem Special.pure_form (h : Special (A^3) (A^5) L c) (ha : A.coeff 0 = 1) :
    reduced (A.map Φ) (contract 7 (L*A^6)) (contract 7 (A^6)) := by
  have he := h.equation
  dsimp only at he
  rw [show L*(A^5)^4=L*A^6*(A^2)^7 by ring,
    show (A^3)^4*(A^5)^3=A^6*(A^3)^7 by ring,
    contract_mul_power (by decide : 7 ≠ 0),contract_mul_power (by decide : 7 ≠ 0),
    Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow] at he
  unfold reduced
  apply mul_right_cancel₀ (pow_ne_zero 6 (ne_zero
    (show (A.map Φ).coeff 0 = 1 by rw [coeff_map,ha,map_one])))
  simp only [GD.radial,derivative_mul,derivative_pow,Nat.cast_ofNat,map_ofNat] at he ⊢
  linear_combination he

theorem reduced.small (hr : reduced D V B) (dv : V.natDegree ≤ 4)
    (dd : D.natDegree ≤ 2) (db : B.natDegree ≤ 1) (hd : D.coeff 2 ≠ 0) :
    B.coeff 1 = 0 := by
  have top (i : ℕ) (hi : V.natDegree ≤ i) :
      (3*V.coeff i + (i:K)*V.coeff i)*D.coeff 2 -
        3*(2*D.coeff 2*V.coeff i) = 3*(B*D^2).coeff (i+2) := by
    have hh := congrArg (fun p : K[X] => p.coeff (i+2)) hr
    change ((3*V+δ V)*D-3*(δ D*V)).coeff (i+2) = (3*(B*D^2)).coeff (i+2) at hh
    rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le
      (show (3*V+δ V).natDegree ≤ i from natDegree_add_le_of_degree_le
        (by compute_degree; exact hi) ((radial_le V).trans hi)) dd,coeff_add,
      coeff_ofNat_mul,radial_coeff,coeff_ofNat_mul,mul_comm (δ D),
      coeff_mul_add_eq_of_natDegree_le hi ((radial_le D).trans dd),
      radial_coeff,coeff_ofNat_mul,Nat.cast_ofNat] at hh
    linear_combination hh
  have ds : (D^2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
  have h₄ := top 4 dv
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add db ds)) (by decide))] at h₄
  have hz : V.coeff 4 = 0 := by grind
  have h₃ := top 3 (Nat.le_of_lt_succ (degree_drop dv hz (by decide)))
  rw [show 3+2=1+4 by decide,coeff_mul_add_eq_of_natDegree_le db ds,sq,
    show 4=2+2 by decide,coeff_mul_add_eq_of_natDegree_le dd dd] at h₃
  grind

theorem reduced.discriminant (hr : reduced D V 1) (h₀ : D.coeff 0 = 1)
    (v₀ : V.coeff 0 = 1) (dd : D.natDegree ≤ 2) :
    D.coeff 1 ^ 2 - 4*D.coeff 2 = 0 := by
  unfold reduced at hr
  rw [one_mul,sq,add_mul,mul_assoc] at hr
  have h₁ := congrArg (fun p : K[X] => p.coeff 1) hr
  have h₂ := congrArg (fun p : K[X] => p.coeff 2) hr
  have h₃ := congrArg (fun p : K[X] => p.coeff 3) hr
  have h₄ := congrArg (fun p : K[X] => p.coeff 4) hr
  have z₃ := coeff_eq_zero_of_natDegree_lt (show D.natDegree < 3 by omega)
  have z₄ := coeff_eq_zero_of_natDegree_lt (show D.natDegree < 4 by omega)
  norm_num [coeff_sub,coeff_add,coeff_ofNat_mul,coeffProduct,Finset.sum_range_succ,
    radial_coeff,h₀,v₀,z₃,z₄] at h₁ h₂ h₃ h₄
  have hh : (D.coeff 1 ^ 2 - 4*D.coeff 2)^2 = 0 := by grind
  exact sq_eq_zero_iff.mp hh

theorem reduced.one (hr : reduced D V (contract 7 (A^6))) (hD : D = A.map Φ)
    (ha : A.coeff 0 = 1) (v₀ : V.coeff 0 = 1)
    (da : A.natDegree ≤ 2) (dv : V.natDegree ≤ 4) : A = 1 := by
  subst D
  have d₀ : (A.map Φ).coeff 0 = 1 := by rw [coeff_map,ha,map_one]
  have dd : (A.map Φ).natDegree ≤ 2 := by rw [natDegree_map]; exact da
  have b₀ : (A^6).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,ha,one_pow]
  have hb : contract 7 (A^6) = 1 := by
    by_cases h₂ : (A.map Φ).coeff 2 = 0
    · apply seventh_one b₀
      have hl := degree_drop dd h₂ (by decide)
      rw [natDegree_map] at hl
      rw [natDegree_pow]; omega
    have db : (contract 7 (A^6)).natDegree ≤ 1 :=
      seventh_degree (by rw [natDegree_pow]; omega)
    apply normalized (by rw [coeff_contract (by decide : 7 ≠ 0),zero_mul,b₀])
    exact Nat.le_of_lt_succ (degree_drop db (hr.small dv dd db h₂) (by decide))
  rw [hb] at hr
  have he := hr.discriminant d₀ v₀ dd
  have hz : A.coeff 1 ^ 2 - 4*A.coeff 2 = 0 := by
    apply frobenius_inj K 7
    simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero,coeff_map] using he
  let a := 4*A.coeff 1
  have eq : A = (linear a)^2 := by
    ext i
    by_cases hi : i ≤ 2
    · interval_cases i <;> norm_num [sq,linear,coeffProduct,Finset.sum_range_succ,
        coeff_C_mul,coeff_X,ha,coeff_one,a] <;> grind
    rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt
      (show (linear a^2).natDegree < i from lt_of_le_of_lt
        (show (linear a^2).natDegree ≤ 2 by unfold linear; compute_degree) (by omega))]
  have hm : contract 7 (linear a^5) = 1 :=
    seventh_one (by simp [coeff_zero_eq_eval_zero,linear]) (by unfold linear; compute_degree; decide)
  rw [eq,show (linear a^2)^6 = linear a^5*linear a^7 by ring,
    contract_mul_power (by decide : 7 ≠ 0),hm,one_mul] at hb
  have hl : linear a = 1 := Polynomial.map_injective Φ (frobenius_inj K 7)
    (by rwa [Polynomial.map_one])
  rw [eq,hl,one_pow]

theorem Special.constant (h : Special (1:K[X]) 1 L c) : False := by
  have he := h.balance.second
  rw [show (↑(21:ℕ) : K[X]) = 0 by rw [CharP.cast_eq_zero_iff _ 7]; decide] at he
  have hl : derivative L = 0 := by simpa [bracket] using he
  have hh := h.equation
  have hm : contract 7 (1:K[X]) = 1 := seventh_one (by simp) (by simp)
  have hd : 3*contract 7 L+δ (contract 7 L) = 3 := by simpa [GD.radial,hm] using hh
  have hu : contract 7 L = 1 := by
    apply normalized (by rw [coeff_contract (by decide : 7 ≠ 0),zero_mul,h.balance.l0])
    have dt : (contract 7 L).natDegree ≤ 2 := seventh_degree (lt_of_le_of_lt h.dl (by decide))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases hi' : 2 < i
    · exact coeff_eq_zero_of_natDegree_lt (dt.trans_lt hi')
    have hc := congrArg (fun p : K[X] => p.coeff i) hd
    rw [coeff_add,coeff_ofNat_mul,radial_coeff,coeff_eq_zero_of_natDegree_lt (show (3:K[X]).natDegree < i by simpa using hi)] at hc
    interval_cases i <;> grind
  have hv := expand_contract 7 hl (by decide)
  rw [hu,map_one] at hv
  exact h.active ⟨rfl,rfl,hv.symm⟩

theorem Special.nonzero (h : Special f g L c) : c ≠ 0 := by
  rintro rfl
  have he := h.diff
  rw [map_zero,zero_mul,mul_zero,sub_eq_zero] at he
  obtain ⟨A,ha,rfl,rfl⟩ := common_base h.balance.f0 h.balance.g0 he
  have da := h.df
  rw [natDegree_pow] at da
  have hv := h.pure_form ha
  have dv : (contract 7 (L*A^6)).natDegree ≤ 4 := by
    apply seventh_degree
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_pow]
    have := h.dl
    omega
  have h₀ : (contract 7 (L*A^6)).coeff 0 = 1 := by
    rw [coeff_contract (by decide : 7 ≠ 0),zero_mul,coeff_zero_eq_eval_zero,
      eval_mul,eval_pow,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,h.balance.l0,
      ha,one_pow,mul_one]
  have ht := hv.one rfl ha h₀ (by omega) dv
  rw [ht,one_pow,one_pow] at h
  exact h.constant

end J2.Octuple380
