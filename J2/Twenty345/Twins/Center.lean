module

public import J2.Twenty345.Twins.First

/-! # Placing the two triple sites at plus and minus one -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} {j : ι}

structure Center (t : Finset ι) (x y : ι → A) (m : ι → ℕ) (u a d : A) (i j : ι) : Prop
    extends Zoom t x y a d where
  form : Shape t m 2 1 2 0
  sites : fibre t m 3 = {i,j}
  diff : i ≠ j
  values : y i = 1 ∧ y j = -1
  sep : Set.InjOn (red y) t
  scale_unit : ∃ v : A, IsUnit v ∧ u = d^4*v

namespace Center
variable (h : Center t x y m u a d i j)
include h

theorem left : i ∈ t ∧ m i = 3 := mem_fibre.mp (by rw [h.sites]; simp : i ∈ fibre t m 3)
theorem right : j ∈ t ∧ m j = 3 := mem_fibre.mp (by rw [h.sites]; simp : j ∈ fibre t m 3)

theorem roots : part t y m 3 = X^2-1 := by
  rw [part,h.sites,ClockReduction.sites,Finset.prod_insert (by simpa using h.diff),Finset.prod_singleton,
    h.values.1,h.values.2,map_neg,map_one]
  ring

theorem unit {R : Type*} [CommRing R] (φ : A →+* R)
    (k : ι) (hk : k ∈ t) (l : ι) (hl : l ∈ t) (hn : k ≠ l) :
    IsUnit ((φ ∘ y) k-(φ ∘ y) l) := by
  rw [Function.comp_apply,Function.comp_apply,← map_sub]
  apply IsUnit.map
  rw [← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero]
  exact fun e => hn (h.sep hk hl e)

end Center

theorem center [CharP (ResidueField A) 5] (p : Patch s x m u) (hu : u ∣ 5)
    (ht : t = fibre s (red x) z) (hs : Shape t m 2 1 2 0) :
    ∃ y a d i j, Center t x y m u a d i j ∧ residue A a = z := by
  have hc : t.card = 5 := shape_card hs
  obtain ⟨y,a,d,v,f,he,h⟩ := p.down ht (by omega)
  have hv := h.small_unit (by omega) (five_scale hu he (by omega) f.small p.ne)
  have hi := (h.unit_clock hv).1
  obtain ⟨i,j,hn,hh⟩ := Finset.card_eq_two.mp hs.triples
  have h₁ : i ∈ t := (mem_fibre.mp (by rw [hh];simp : i ∈ fibre t m 3)).1
  have h₂ : j ∈ t := (mem_fibre.mp (by rw [hh];simp : j ∈ fibre t m 3)).1
  have hu' : IsUnit (y i-y j) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero]
    exact fun e => hn (hi h₁ h₂ e)
  have h₂' : IsUnit (2:A) := by
    simpa only [Int.cast_ofNat] using (five_int (A := A) (by decide : ¬(5:ℤ) ∣ 2))
  obtain ⟨r,hr⟩ := h₂'.exists_right_inv
  let b := (y i-y j)*r
  have hb : IsUnit b := hu'.mul (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hr))
  obtain ⟨q,hq⟩ := hb.exists_right_inv
  let e := y i-b
  let w := fun k => (y k-e)*q
  have hw (k : ι) : y k = e+b*w k := by
    unfold w
    linear_combination (e-y k)*hq
  have h₀ : b*2 = y i-y j := by unfold b; linear_combination (y i-y j)*hr
  refine ⟨w,a+d*e,d*b,i,j,⟨⟨?_,mul_ne_zero f.ne hb.ne_zero,
    by rw [map_mul,f.small,zero_mul]⟩,hs,hh,hn,⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro k hk
    rw [f.scale k hk,hw k]
    ring
  · apply mul_left_cancel₀ hb.ne_zero
    rw [mul_one]
    have h := hw i
    unfold e at h
    linear_combination -h
  · apply mul_left_cancel₀ hb.ne_zero
    have h := hw j
    unfold e at h
    linear_combination -h+h₀
  · intro k hk l hl hkl
    apply hi hk hl
    change residue A (w k) = residue A (w l) at hkl
    simp only [red,Function.comp_apply,hw k,hw l,map_add,map_mul,hkl]
  · have hb' := IsUnit.of_mul_eq_one _ ((mul_comm ..).trans hq)
    refine ⟨q^4*v,(hb'.pow 4).mul hv,?_⟩
    rw [he,hc,show (5:ℕ)-1 = 4 by decide,mul_pow,← mul_assoc _ _ v,mul_assoc _ (b^4),
      ← mul_pow,hq,one_pow,mul_one]
  rw [map_add,map_mul,f.small,zero_mul,add_zero]
  exact (f.center h₁).symm.trans (mem_fibre.mp (ht ▸ h₁ : i ∈ fibre s (red x) z)).2

end J2.Twenty345.Twins
