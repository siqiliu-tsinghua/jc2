module

public import J2.IntegralAxis.Survival
public import J2.Good.IntegralJet

/-! # Good reduction for the centered angle and all its root coefficients -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD Good

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial
variable {E : Type*} [Field E] {O : ValuationSubring K}
    {P₁ P₂ P₃ : Polynomial O}

theorem reduce_coeff (ρ : O →+* E) (h : Agree q (P₁.map O.subtype) (Good.dilate r f))
    (hi : i < q) (hv : f.coeff i = 0) : (P₁.map ρ).coeff i = 0 := by
  have he := h.coeff hi
  rw [coeff_map,coeff_dilate,hv,zero_mul,← map_zero O.subtype] at he
  rw [coeff_map,O.subtype_injective he,map_zero]

theorem reduce_power (ρ : O →+* E) (h : Agree q f (φ^n))
    (hf : P₁.map O.subtype = Good.dilate r f) (hφ : Agree q (P₃.map O.subtype) (Good.dilate r φ)) :
    Agree q (P₁.map ρ) (P₃.map ρ^n) := by
  rw [← Polynomial.map_pow]
  apply Agree.map
  apply Agree.of_map O.subtype O.subtype_injective
  have hh : Agree q (Good.dilate r f) (Good.dilate r (φ^n)) := agree_stretch h r
  rw [map_pow] at hh
  rw [hf,Polynomial.map_pow]
  exact hh.trans (hφ.pow n).symm

theorem Root.reduce (h : Root k f g φ) (hk : 0 < k) (ρ : O →+* E)
    (hf : P₁.map O.subtype = Good.dilate r f) (hg : P₂.map O.subtype = Good.dilate r g)
    (hn : (P₁.map ρ)^4 ≠ (P₂.map ρ)^3) :
    ∃ P₃ : Polynomial O, Agree (7*k-1) (P₃.map O.subtype) (Good.dilate r φ) ∧
      Root k (P₁.map ρ) (P₂.map ρ) (P₃.map ρ) := by
  have hp : P₁.coeff 0 = 1 := by
    apply O.subtype_injective
    rw [← coeff_map,hf,coeff_dilate,h.f0 hk,pow_zero,mul_one,map_one]
  have he : Agree (7*k-1) (φ*f) g := by
    have hl := (Agree.refl φ).mul h.cube
    rw [← pow_succ'] at hl
    exact hl.trans h.fourth.symm
  have hd : Agree (7*k-1) (Good.dilate r (φ*f)) (Good.dilate r g) := agree_stretch he r
  rw [map_mul,← hf,← hg] at hd
  obtain ⟨P₃,hφ⟩ := integral_jet O.subtype hp hd
  refine ⟨P₃,hφ,(degree_reduce ρ hf).trans h.df,(degree_reduce ρ hg).trans h.dg,?_,
    reduce_coeff ρ hφ (by omega) h.center,reduce_power ρ h.cube hf hφ,reduce_power ρ h.fourth hg hφ,hn⟩
  have hx := hφ.coeff (by omega : 0 < 7*k-1)
  rw [coeff_map,coeff_dilate,h.base,pow_zero,mul_one,← map_one O.subtype] at hx
  rw [coeff_map,O.subtype_injective hx,map_one]

variable [CharZero K] [IsAlgClosed K] [CharP E p] [IsAlgClosed E]

theorem Root.specialize (h : Root k f g φ) (hk : 0 < k) (hp : 12*k < p)
    (hj : j ≠ 0) (ht : GD.theta 4 3 f g = C j*X^(7*k-1)) (ρ : O →+* E) :
    ∃ (r : K) (P₁ P₂ P₃ : Polynomial O), r ≠ 0 ∧
      Agree (7*k-1) (P₃.map O.subtype) (Good.dilate r φ) ∧ Root k (P₁.map ρ) (P₂.map ρ) (P₃.map ρ) := by
  obtain ⟨l,hl,hd⟩ := balance (by decide) (by decide) (by omega : 0 < 7*k-1)
    (h.f0 hk) (h.g0 hk) hj ht
  have hf := h.df
  have hg := h.dg
  let b : Fin 3 → Polynomial K := ![f,g,l]
  have hb (i : Fin 3) : (b i).natDegree ≤ 12*k := by
    fin_cases i <;> simp only [b,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.reduceFinMk] <;> omega
  have hz (i : Fin 3) : (b i).coeff 0 = 1 := by
    fin_cases i
    · exact h.f0 hk
    · exact h.g0 hk
    · exact hl.l0
  have hx : ∃ i, (b i).natDegree ≠ 0 := by
    by_contra! hn
    have h₁ : f.natDegree = 0 := hn 0
    have h₂ : g.natDegree = 0 := hn 1
    exact h.distinct (by rw [eq_C_of_natDegree_eq_zero h₁,eq_C_of_natDegree_eq_zero h₂,
      h.f0 hk,h.g0 hk,map_one,one_pow,one_pow])
  obtain ⟨r,w,hr,hw,i,m,hm,hi⟩ := integral_family O b hb hz hx
  have h₁ : (w 0).map O.subtype = Good.dilate r f := hw 0
  have h₂ : (w 1).map O.subtype = Good.dilate r g := hw 1
  have h₃ : (w 2).map O.subtype = Good.dilate r l := hw 2
  have hn : ((w 0).map ρ)^4 ≠ ((w 1).map ρ)^3 := by
    intro he
    have hu : Balance 4 3 (7*k-1) (w 0) (w 1) (w 2) := by
      apply Balance.of_map O.subtype O.subtype_injective
      rw [h₁,h₂,h₃]
      exact hl.dilation r
    have hv : Good.Segment 4 3 (7*k-1) f g := ⟨h.f0 hk,h.g0 hk,by rw [ht]; exact dvd_mul_left ..⟩
    have hgap := (hv.reduce ρ h₁ h₂).gap
    rw [← bracket_eq] at hgap
    obtain ⟨ha,hb',hc⟩ := centered_rigid hk hp (hu.map ρ)
      ((degree_reduce ρ h₁).trans hf) ((degree_reduce ρ h₂).trans hg)
      (by have := degree_reduce ρ h₃; omega)
      (reduce_coeff ρ (q := 2) (r := r) (by rw [h₁]; exact Agree.refl _) (by decide) (h.f1 hk))
      (reduce_coeff ρ (q := 2) (r := r) (by rw [h₂]; exact Agree.refl _) (by decide) (h.g1 hk)) hgap he
    have he' : (w i).map ρ = 1 := by fin_cases i <;> assumption
    have hh := congrArg (fun u => coeff u m) he'
    simp [hi,coeff_one,hm] at hh
  obtain ⟨P₃,he,hr'⟩ := h.reduce hk ρ h₁ h₂ hn
  exact ⟨r,w 0,w 1,P₃,hr,he,hr'⟩

end J2.IntegralAxis
