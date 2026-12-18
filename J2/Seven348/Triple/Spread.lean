module

public import J2.Seven348.Input
public import J2.ClockReduction.Input

/-! # Integral clock positions from the two normalized sevenfold sites -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing ClockReduction

variable {K : Type*} [Field K] {s : Finset K} {A : ValuationSubring K}
    {x : K → A} {c : A} {w : K → ℤ} {r : K} {f : K[X]}

theorem weight_bound (h : 3*f.natDegree = 4*18)
    (hc : s.card = 18) (hm : ∑ z ∈ s, f.rootMultiplicity z = f.natDegree)
    (t : Finset K) (ht : t ⊆ s) :
    (∑ z ∈ t, (3*(f.rootMultiplicity z:ℤ)-4)).natAbs < 17*17 := by
  have h₁ := Finset.card_le_card ht
  have h₂ := Finset.sum_le_sum_of_subset ht (f := fun z => f.rootMultiplicity z)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    ← Nat.cast_sum]
  omega

theorem scale [CharP (ResidueField A) 17]
    (h : Signed s x w c (C 1)) (hi : Set.InjOn x s)
    (hs : Spread s (red x)) (hc : s.card = 18)
    (hw : ∀ t ⊆ s, (∑ z ∈ t, w z).natAbs < 17*17) (hn : c ≠ 0) :
    ∃ t : A, IsUnit t ∧ c = 17*t := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hh := h.map (residue A)
  rw [Polynomial.map_C,map_one] at hh
  obtain ⟨a,_,d,hd,he⟩ := h.unit (p := 17) hi
    (by rw [Polynomial.map_C,map_one]) one_ne_zero hs hc.le
  exact unit_prime hn hd he (hw _ (fibre_sub _ _ _)) (hh.frobenius one_ne_zero hc)

theorem integral [CharZero K] (A : ValuationSubring K) [CharP (ResidueField A) 17]
    (h : Signed s id w r (C 1)) (hc : s.card = 18)
    (h₀ : (0:K) ∈ s) (h₁ : (1:K) ∈ s) (h₂ : w 0 = 17)
    (hw : ∀ t ⊆ s, (∑ z ∈ t, w z).natAbs < 17*17) (hn : r ≠ 0) :
    (∀ z ∈ s, z ∈ A) ∧ ∃ t : A, IsUnit t ∧ r = 17*A.subtype t := by
  obtain ⟨y,a,d,c,hd,he,hc',hi,hs,g⟩ := h.normalize hn A (by omega) (h.injective hn one_ne_zero)
  obtain ⟨t,ht,hc'⟩ := scale g hi hs hc hw hc'
  have hg : gap s y 0 = t := by
    have hh := g _ h₀
    rw [h₂,Int.cast_ofNat,eval_C,mul_one,hc'] at hh
    exact mul_left_cancel₀ (by norm_num : (17:A) ≠ 0) hh
  have hu : IsUnit (y 1-y 0) := by
    rw [← neg_sub (y 0)]
    apply IsUnit.neg
    exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => y 0-y j)
      (Finset.mem_erase.mpr ⟨one_ne_zero,h₁⟩)) (hg.symm ▸ ht : IsUnit (gap s y 0))
  obtain ⟨e,he'⟩ := hu
  have hx (z : K) (hz : z ∈ s) : z = d*A.subtype (y z-y 0) := by
    rw [map_sub]
    have ha := he 0 h₀
    have hb := he z hz
    simp only [id] at ha hb
    linear_combination hb-ha
  have hd' : d = A.subtype (↑e⁻¹ : A) := by
    have ha := hx _ h₁
    rw [← he'] at ha
    calc
      _ = d*A.subtype ((e:A)*(↑e⁻¹:A)) := by rw [Units.mul_inv,map_one,mul_one]
      _ = _ := by rw [map_mul,← mul_assoc,← ha,one_mul]
  constructor
  · intro z hz
    rw [hx z hz,hd',← map_mul]
    exact ((↑e⁻¹:A)*(y z-y 0)).property
  refine ⟨(↑e⁻¹:A)^(s.card-1)*t,(e⁻¹.isUnit.pow _).mul ht,?_⟩
  have hh := h _ h₀
  rw [h₂,Int.cast_ofNat,eval_C,mul_one,gap_affine h₀ id (A.subtype ∘ y) a d he] at hh
  rw [← hh,← gap_map,hg,hd',map_mul,map_pow]

end J2.Seven348.Triple
