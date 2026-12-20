module

public import J2.FourHundred.SixTenMinor
public import J2.Orbit360.AxisClose
public import J2.Residue.RootSum
import J2.MomentOrder.Group
import J2.Orbit360.QuintMoment

/-! # Reading the order-fifteen residue at the double root -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.SixTen
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] {M : ℕ → K[X]} {h i j m k : ℕ}
    {P Q H R S U V B G : Plane K} {z J a b v : K} {f : K[X]}

structure Scene (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 3 5 10 4 15 P Q f J where
  heavy : f.rootMultiplicity 0 = 12
  light : f.rootMultiplicity z = 2

namespace Scene
variable [CharZero K] [IsAlgClosed K] (s : Scene P Q f J z)
include s

theorem high (hj : j ≤ 12) (hi : 5*i < 4*(13+j))
    (hv : Value (center 0 Q) (center 0 (y K^j*P^2)) 60 512 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := (s.toFace.chart s.heavy (by decide)).forced
    (a := 4) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨α,β,T,hc⟩ := Orbit360.Quint.swap_carry path
  rw [← map_pow] at hc
  refine hc.early hv (by decide) t.ap t.bp t.second (t.first.inward_power 2)
    (d := 4*j) ?_ (by omega) (by omega)
  rw [map_pow,pow_mul]
  apply pow_dvd_pow_of_dvd _ j
  simp only [test,subst_y,map_zero,zero_add]
  exact dvd_add (dvd_add (dvd_mul_right ..)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide : 4 ≤ 5)) _))
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 4 ≤ 2*5)) _)

theorem get (t : Minors.Table Q (P^2) B 75 512 6 M) (hi : i ≤ 15)
    (hj : j ≤ 12) (he : 5*i < 4*(13+j)) :
    Value (center z Q) (center z (y K^j*P^2)) 10 512 i ((M j).coeff i) := by
  classical
  have ht : AtIndex Q (y K^j*P^2) (5*15) 512 i ((M j).coeff i) := by
    obtain ⟨R,hr,hd⟩ := t j hj
    exact ⟨_,R,hr,by rw [← hd,slice_coeff]⟩
  obtain ⟨w,hw,hv⟩ := ht.root_sum (c := 1) (f := f) (by rw [map_one,one_mul,s.second])
    one_ne_zero s.monic s.degree (by decide) (by decide) (by omega)
  have hz : z ∈ f.roots.toFinset := (GD.root_mem s.monic.ne_zero).mpr (by rw [s.light]; decide)
  have hn : z ≠ 0 := by
    intro ha
    have := s.light
    rw [ha,s.heavy] at this
    contradiction
  rw [← hw,Finset.sum_eq_single_of_mem z hz]
  · have hx := hv z ((mem_roots s.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    rw [s.light] at hx
    exact hx
  intro u hu huz
  have hx := hv u ((mem_roots s.monic.ne_zero).mp (Multiset.mem_toFinset.mp hu))
  by_cases h : u = 0
  · subst u
    rw [s.heavy] at hx
    exact s.high hj he hx
  have hc := three_orders s.monic.ne_zero h huz hn.symm
  rw [s.heavy,s.light,s.degree] at hc
  have hm := (GD.root_mem s.monic.ne_zero).mp hu
  rw [map_mul] at hx
  exact MomentOrder.light ((s.source.swap.power 2).centered u) (l := 5)
    (by omega) (by decide) (by push_cast; omega) (by omega) (by omega) hx

theorem vanish (t : Minors.Table Q (P^2) B 75 512 6 M)
    (hc : RationalMinors.Cap 75 325 5 10 512 6 M) :
    Vanishes (center z Q) (center z (y K^6*P^2)) 10 512 15 := by
  have h : Bounds M := by
    refine ⟨hc,?_⟩
    intro i j hi hj he
    have h₁ := s.get t hi.le hj he
    rw [map_mul] at h₁
    exact MomentOrder.light ((s.source.swap.power 2).centered z) (l := 10)
      (by omega) (by decide) (by push_cast; omega) (by decide) le_rfl h₁
  have hv := s.get t (i := 15) (j := 6) le_rfl (by decide) (by decide)
  rw [h.fourth] at hv
  exact hv

end Scene

end J2.FourHundred.SixTen
