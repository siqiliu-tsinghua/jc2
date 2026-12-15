module

public import J2.DoubleSeven.Certificates

/-! # Selecting a signed mark above 5189 -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

open Good IsLocalRing TwoTwentyEight
open Check (value)

variable {K : Type*} [Field K] {A : ValuationSubring K} [CharP (ResidueField A) 5189]
    {p ν R S α x y J m ε c : K} {D : K} {i j : Fin 5} {a b : Bool}

theorem compatible (A : ValuationSubring K) [CharP (ResidueField A) 5189]
    (i : Fin 5) (a : Bool) : (tag i a).Compatible i (ResidueField A) := by
  let : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩
  exact (tags i a).map (ZMod.castHom (dvd_refl 5189) _)

theorem two (A : ValuationSubring K) [CharP (ResidueField A) 5189] :
    (2:ResidueField A) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]
  decide

theorem pick_sign (hr : Red A R (tag i false).R) (hs : Red A S (tag i false).S)
    (he : S = 2*R*α-α^2) :
    ∃ a, Red A R (tag i a).R ∧ Red A S (tag i a).S ∧ Red A (R-α) (tag i a).l := by
  have hv := (hr.pow 2).sub hs
  rw [show R^2-S = (R-α)^2 by rw [he]; ring] at hv
  obtain ⟨l,h,e⟩ := hv.root (by decide)
  have hd := (compatible A i false).2.2.2.2.2.1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans hd.symm) with hu|hu
  · exact ⟨false,hr,hs,hu ▸ h⟩
  obtain ⟨h₀,h₁,h₂⟩ := signs i
  have ht : ((tag i true).l:ResidueField A) = -↑(tag i false).l := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add,h₀,CharP.cast_eq_zero _ 5189]
  exact ⟨true,by rw [h₁]; exact hr,by rw [h₂]; exact hs,by rw [ht,← hu]; exact h⟩

theorem Angle.select [CharZero K] (h : Angle p ν R S)
    (A : ValuationSubring K) [CharP (ResidueField A) 5189] (he : S = 2*R*α-α^2) :
    p ≠ 0 ∧ ∃ i a, Signed A (tag i a) R S α (ν*(R-α)^8/p^5) := by
  obtain ⟨σ,f,e,rfl,rfl,hr,hs⟩ := h.data
  obtain ⟨i,u⟩ := Angular.marks A f e
  obtain ⟨hz,_,_,hR,hS,_⟩ := compatible A i false
  have r := u.l6.solve u.z hz hr ((mul_comm ..).trans hR)
  have s := u.l7.solve u.z hz hs ((mul_comm ..).trans hS)
  obtain ⟨a,v,w,l⟩ := pick_sign r s he
  obtain ⟨_,hl,hd,_,_,_,hv,ht,hq,x₀,x₁,x₂⟩ := compatible A i a
  refine ⟨u.z.ne hz,i,a,v,w,l,?_,hd,hl,ht,hq,Tag.interpolate _ (two A) x₀ x₁ x₂⟩
  exact ((u.p7.mul u.q10).mul (l.pow 8)).solve (u.z.pow 5) (pow_ne_zero 5 hz)
    (mul_div_cancel₀ _ (pow_ne_zero _ (u.z.ne hz))) ((mul_comm ..).trans hv)

theorem Sample.reduce [CharZero K] (h : Sample x m ε J c y) (hm : m ≠ 0)
    (A : ValuationSubring K) [CharP (ResidueField A) 5189] :
    ∃ i a D, Red A D (tag i a).D ∧ ((tag i a).D:ResidueField A) ≠ 0 ∧
      ε*J*c^8 = m^13*D ∧
      ∀ s, Red A x s → Red A (m*y/c) ((tag i a).phi s) := by
  obtain ⟨p,ν,R,S,α,β,γ,t,w,u,v,h₀,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hp,i,a,d⟩ := h₀.select A h₁
  have he : ε*J*c^8 = m^13*(ν*(R-α)^8/p^5) := by
    rw [← mul_div_assoc,eq_div_iff (pow_ne_zero 5 hp)]
    linear_combination h₃
  have hc : c ≠ 0 := by
    intro hz
    apply mul_ne_zero (pow_ne_zero 13 hm) (d.invariant.ne d.unit)
    rw [← he,hz,zero_pow (by decide : 8 ≠ 0),mul_zero]
  refine ⟨i,a,_,d.invariant,d.unit,he,?_⟩
  intro s hs
  have hq : m*y/c = (γ-6*β+12*α)/(R-α) := by
    rw [div_eq_div_iff hc (d.phase.ne d.simple),mul_comm _ c,h₄]
  rw [hq]
  exact d.read h₂ hs (two A)

end J2.DoubleSeven
