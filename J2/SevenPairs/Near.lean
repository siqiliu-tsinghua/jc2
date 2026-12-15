module

public import J2.SevenPairs.Frames

/-! # Centering and normalizing the quadratic partner of the near frame -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

theorem poly_two (h : g.natDegree ≤ 2) :
    g = C (g.coeff 2)*X^2+C (g.coeff 1)*X+C (g.coeff 0) := by
  ext i
  rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  by_cases hi : i ≤ 2
  · interval_cases i <;> simp
  rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),add_zero,add_zero]

theorem cross_row (he : cross f (C b*X^2+C d*X+C a) = C c) (i : ℕ) :
    (3*(i:K)-4)*b*f.coeff i+(3*((i:K)+1)-2)*d*f.coeff (i+1)+
      3*((i:K)+2)*a*f.coeff (i+2) = 0 := by
  have hu : X*cross f (C b*X^2+C d*X+C a) =
      (3*GD.radial f-4*f)*C b*X^2+(3*GD.radial f-2*f)*C d*X+
        3*GD.radial f*C a := by
    simp only [cross,GD.radial,map_add,derivative_C_mul,derivative_C,derivative_pow,
      derivative_X,Nat.cast_ofNat,Nat.reduceSub,pow_one,map_ofNat]
    ring
  rw [he] at hu
  have h := congrArg (fun p : K[X] => p.coeff (i+2)) hu
  rw [coeff_X_mul,coeff_C,ite_eq_right (by omega),coeff_add,coeff_add,coeff_mul_X_pow,
    coeff_mul_X,mul_comm _ (C b),mul_comm _ (C d),mul_comm _ (C a),
    coeff_C_mul,coeff_C_mul,coeff_C_mul] at h
  simp only [coeff_sub,coeff_ofNat_mul,GD.radial_coeff,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat] at h
  linear_combination -h

variable [CharP K 17]

theorem Near.quad (h : Near f g) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ g = C b*X^2+C a := by
  obtain ⟨c,hc⟩ := h.source
  rw [poly_two h.dg] at hc
  have hv := cross_row hc 6
  have hf : f.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by decide))
  norm_num [h.center,h.top,hf] at hv
  have hn : (19:K) ≠ 0 := by
    have ht := CharP.cast_eq_zero K 17
    have ho := natCast_nonzero (K := K) (p := 17) (by decide : 0 < 2) (by decide)
    norm_num at ht ho
    intro he
    apply ho
    linear_combination he-ht
  have hx : g.coeff 1 = 0 := hv.resolve_left hn
  have hg := poly_two h.dg
  rw [hx,map_zero,zero_mul,add_zero] at hg
  have h₂ : g.coeff 2 ≠ 0 := by
    intro hz
    have ht := cross_row hc 5
    norm_num [hz,hx,h.top] at ht
    have ha : g.coeff 0 = 0 := by
      have hw : (4:K) ≠ 0 := by
        exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 4) (by decide)
      have hu := CharP.cast_eq_zero K 17
      norm_num at hu
      exact ht.resolve_left (fun ha => hw (by linear_combination ha-hu))
    exact h.gn (by rw [hg,ha,hz,map_zero,zero_mul,zero_add])
  refine ⟨_,_,?_,h₂,hg⟩
  intro hz
  obtain ⟨i,hi,hi'⟩ := h.lower
  have ht := cross_row hc i
  rw [hx,hz,mul_zero,mul_zero,zero_mul,zero_mul,add_zero,add_zero] at ht
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hi')).resolve_right h₂
  have he : (↑(3*i:ℕ):K) = ↑(4:ℕ) := by push_cast; exact sub_eq_zero.mp hh
  have hv := (CharP.natCast_eq_natCast K 17).mp he
  interval_cases i <;> exact absurd hv (by decide)

theorem Near.normalize [IsAlgClosed K] (h : Near f g) :
    ∃ p : K[X], Near p (X^2+1) := by
  obtain ⟨a,b,ha,hb,hg⟩ := h.quad
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (a/b) (by decide : 0 < 2)
  have hn : d ≠ 0 := fun hv => div_ne_zero ha hb (by rw [← hd,hv]; simp)
  have ht : (C d*X).natDegree = 1 := by rw [natDegree_C_mul hn,natDegree_X]
  let p := C (d^7)⁻¹*Good.dilate d f
  have hp : p.natDegree = 7 := by
    rw [show p = _ from rfl,natDegree_C_mul (inv_ne_zero (pow_ne_zero _ hn)),deg_scale hn,h.df]
  have hv : C a⁻¹*g.comp (C d*X) = X^2+1 := by
    rw [hg,add_comp,mul_comp,C_comp,pow_comp,X_comp,C_comp,mul_pow,← map_pow,hd,
      ← mul_assoc,← map_mul,mul_div_cancel₀ _ hb,mul_add,← mul_assoc,← map_mul,
      inv_mul_cancel₀ ha,map_one,one_mul]
  obtain ⟨c,hc⟩ := h.source
  obtain ⟨i,hi,hi'⟩ := h.lower
  have hs := h.cube.transform _ ht (inv_ne_zero (pow_ne_zero 7 hn)) (inv_ne_zero ha)
  rw [hv] at hs
  refine ⟨p,⟨⟨?_,hp,⟨i,hi,?_⟩,hs,?_⟩,?_,?_,⟨(d^7)⁻¹*a⁻¹*d*c,?_⟩⟩⟩
  · rw [show p = _ from rfl,coeff_C_mul,coeff_dilate,h.top,one_mul,inv_mul_cancel₀ (pow_ne_zero _ hn)]
  · rw [show p = _ from rfl,coeff_C_mul,coeff_dilate]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hn)) (mul_ne_zero hi' (pow_ne_zero _ hn))
  · exact fun hz => (zero_ne_one : (0:K) ≠ 1) (by simpa using (congrArg (eval 0) hz.symm))
  · rw [show p = _ from rfl,coeff_C_mul,coeff_dilate,h.center,zero_mul,mul_zero]
  · exact (natDegree_add_le ..).trans (by rw [natDegree_X_pow,natDegree_one]; decide)
  rw [← hv]
  change cross (C _ * f.comp (C d*X)) _ = _
  rw [cross_change,derivative_C_mul,derivative_X,mul_one,hc,C_comp,map_mul,map_mul]
  simp only [map_mul]

def base (K : Type*) [Field K] : K[X] := X*(X^2-2)*((X^2)^2-3*X^2+9)

theorem base_cross : cross (base K) (X^2+1) = C (-54) := by
  have hp : (17:K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (K[X]) 17
  simp only [cross,base,derivative_mul,map_add,map_sub,derivative_pow,derivative_X,
    derivative_ofNat,derivative_one,map_neg,map_ofNat,Nat.cast_ofNat,Nat.reduceSub]
  linear_combination (X^8-2*X^6+9*X^2)*hp

theorem base_regular : (base K).Separable := by
  have hn : (-54:K) ≠ 0 := by
    have hp : (17:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 17
    have ht : (3:K) ≠ 0 := by
      exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 3) (by decide)
    intro hh
    exact ht (by linear_combination -hh-3*hp)
  rw [separable_def']
  refine ⟨C (-54:K)⁻¹*(-2*derivative (X^2+1)),C (-54:K)⁻¹*(3*(X^2+1)),?_⟩
  have he : C (-54:K)⁻¹ * cross (base K) (X^2+1) = 1 := by
    rw [base_cross,← map_mul,inv_mul_cancel₀ hn,map_one]
  unfold cross at he
  linear_combination he

theorem Near.unique (h : Near f (X^2+1)) : f = base K := by
  obtain ⟨c,hc⟩ := h.source
  have hx : base K = X^7-5*X^5+15*X^3-18*X := by unfold base; ring
  have hle : (f-base K).natDegree ≤ 6 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,hx,coeff_sub,coeff_add,coeff_sub,coeff_X_pow,
      coeff_ofNat_mul,coeff_X_pow,coeff_ofNat_mul,coeff_X_pow,coeff_ofNat_mul,coeff_X]
    rcases eq_or_lt_of_le (by omega : 7 ≤ i) with rfl|hu
    · norm_num [h.top]
    rw [coeff_eq_zero_of_natDegree_lt (h.df.trans_lt hu)]
    simp [show i ≠ 7 by omega,show i ≠ 5 by omega,show i ≠ 3 by omega,
      show 1 ≠ i by omega]
  by_contra hh
  let p := f-base K
  have he : cross p (C 1*X^2+C 0*X+C 1) = C (c- -54) := by
    have h₀ := base_cross (K := K)
    rw [map_sub]
    simp only [p,cross,map_sub,map_one,map_zero,one_mul,zero_mul,add_zero] at hc h₀ ⊢
    linear_combination hc-h₀
  have hr := cross_row he p.natDegree
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree+2),
    coeff_natDegree,mul_zero,mul_zero,add_zero,add_zero,mul_one] at hr
  have hu := (mul_eq_zero.mp hr).resolve_right (leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hh))
  have hv : (↑(3*p.natDegree:ℕ):K) = ↑(4:ℕ) := by push_cast; exact sub_eq_zero.mp hu
  have ht := (CharP.natCast_eq_natCast K 17).mp hv
  change p.natDegree ≤ 6 at hle
  interval_cases p.natDegree <;> exact absurd ht (by decide)

end J2.SevenPairs
