module

public import J2.NineSides.Clock
public import J2.NineSides.Index
public import J2.Poles.TwoContributors

/-! # The fifth powers of the separations exclude opposite residues -/

@[expose] public section
noncomputable section
namespace J2.NineSides
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] in
theorem amplitudes {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hf : f ≠ 0) (hd : f.natDegree = m+m+n)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h₀ : f.rootMultiplicity 0 = m) (h₁ : f.rootMultiplicity b = m)
    (h₂ : f.rootMultiplicity c = n) :
    ∃ k : K, k ≠ 0 ∧ amplitude f m 0 = k*c^n ∧ amplitude f m b = k*(b-c)^n := by
  have hl := three_exact (GD.unit_monic hf) ((GD.unit_degree hf).trans hd)
    hb hc hbc ((GD.unit_order hf 0).trans h₀) ((GD.unit_order hf b).trans h₁)
    ((GD.unit_order hf c).trans h₂)
  have hg := leadingCoeff_ne_zero.mpr hf
  have he : f = X^m*(X-C b)^m*(X-C c)^n*C f.leadingCoeff := by
    rw [← hl,GD.unitLeading,mul_assoc,← map_mul,inv_mul_cancel₀ hg,map_one,mul_one]
  have h₀' : f = (X-C 0)^m*((X-C b)^m*(X-C c)^n*C f.leadingCoeff) := he.trans (by simp; ring)
  have h₁' : f = (X-C b)^m*(X^m*(X-C c)^n*C f.leadingCoeff) := he.trans (by ring)
  refine ⟨b^m*f.leadingCoeff,mul_ne_zero (pow_ne_zero m hb) hg,?_⟩
  simp only [amplitude_factor h₀',amplitude_factor h₁',eval_mul,eval_pow,eval_X,eval_sub,eval_C,
    zero_sub,hm.neg_pow,hn.neg_pow]
  constructor <;> ring

theorem separate {d t : K} (hJ : J ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0)
    (he : a^2+b^2 = -5*a*b)
    (h₁ : Eightfold.Angle.Law (3*J) (u*a^3*d) w)
    (h₂ : Eightfold.Angle.Law (3*J) (u*b^3*t) (-w))
    (hg : 455*d^5*(v*a^5) = -243*J*(u*a^3))
    (hh : 455*t^5*(v*b^5) = -243*J*(u*b^3)) : False := by
  have hc := h₁.opposite (mul_ne_zero (by norm_num) hJ) h₂
  refine conflict ha hb (mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ ha)) hd)
    (mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ hb)) ht) he ?_ hc
  have h' : d^5*a^2 = t^5*b^2 := by
    apply mul_left_cancel₀ (show 455*v*a^3*b^3 ≠ 0 by simp [ha,hb,hv])
    linear_combination b^3*hg-a^3*hh
  linear_combination u^5*a^13*b^13*h'

theorem approach : TwinNine.Approach 21 4 2 91 23 :=
  ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩

variable [IsAlgClosed K]

open scoped Classical

theorem reverse (h : Face 2 3 21 4 21 P Q f J) (hp : Level (dir 1 6) P 42)
    (hq : Level (dir 1 6) Q 63) : AtIndex P Q 42 180 23 0 := by
  have ht : Bound (dir 1 ↑(6:ℕ)) P (↑(42:ℕ)*↑(6:ℕ)) := hp
  have hm : MonicY P 42 := by
    refine ⟨ht.axis_of_level (by decide),?_⟩
    have hd : (f^2).natDegree = 42 := by rw [natDegree_pow,h.degree]
    rw [ht.slice_corner,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff,map_one]
  obtain ⟨R,t⟩ := table hm (by decide) (by decide : 0 < 6) ht (n := 63) hq
  simpa only [pow_one] using t.power_vanish (i := 23) (j := 109) (G := 210) (H := 315)
    (p := 1) (by decide) (by decide) h.source (by decide) rfl rfl
    (by decide) rfl (by decide) 180

theorem opposite (h : Face 2 3 21 4 21 P Q f J) (hb : b ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 9) (h₁ : f.rootMultiplicity b = 9)
    (hv : AtIndex P Q 42 180 23 0) :
    ∃ v : K, Value (center 0 P) (center 0 Q) 18 180 23 v ∧
      Value (center b P) (center b Q) 18 180 23 (-v) := by
  obtain ⟨w,hs,hw⟩ := AtIndex.root_sum (r := 2) (m := 21) hv
    (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hn := h.monic.ne_zero
  have ht : ∑ t ∈ ({b,0} : Finset K), w t = 0 := by
    refine Eq.trans (Finset.sum_subset ?_ ?_) hs
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      apply (GD.root_mem hn).mpr
      rcases ht with rfl|rfl <;> omega
    intro t ht he
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    have hu := three_orders hn he.1 he.2 hb
    rw [h₀,h₁,h.degree] at hu
    have hh := (GD.root_mem hn).mp ht
    exact h.light_through hh (l := 3) (by omega) (n := 23) (by decide)
      (by decide) (by decide) le_rfl (hw t ((rootMultiplicity_pos hn).mp hh))
  rw [Finset.sum_pair hb] at ht
  have hd (t : K) (he : f.rootMultiplicity t = 9) :
      Value (center t P) (center t Q) 18 180 23 (w t) := by
    have hu := hw t ((rootMultiplicity_pos hn).mp (by omega))
    rwa [he] at hu
  exact ⟨w 0,hd _ h₀,by rw [← eq_neg_of_add_eq_zero_left ht]; exact hd _ h₁⟩

theorem exclude (h : Face 2 3 21 4 21 P Q f J) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h₀ : f.rootMultiplicity 0 = 9) (h₁ : f.rootMultiplicity b = 9)
    (h₂ : f.rootMultiplicity c = 3) (hi : Index 2 3 21 101 P Q f 91)
    (hv : AtIndex P Q 42 180 23 0) : False := by
  obtain ⟨S,hS⟩ := h.clock
  have he := spacing hS h.degree hb hc hbc h₀ h₁ h₂
  obtain ⟨w,hw,hw'⟩ := opposite h hb h₀ h₁ hv
  obtain ⟨F,G,e,t,l⟩ := hi.witness
  obtain ⟨x,hx,qx,ex⟩ := TwinNine.response approach h h₀ hi e t l hw
  obtain ⟨y,hy,qy,ey⟩ := TwinNine.response approach h h₁ hi e t l hw'
  have hd := l.degree
  rw [h.degree] at hd
  have ha := l.orders (by decide) 0
  have ha' := l.orders (by decide) b
  have ha'' := l.orders (by decide) c
  rw [h₀] at ha
  rw [h₁] at ha'
  rw [h₂] at ha''
  obtain ⟨u,hu,hu₀,hu₁⟩ := amplitudes (by decide : Odd 9) (by decide : Odd 3)
    h.monic.ne_zero h.degree hb hc hbc h₀ h₁ h₂
  obtain ⟨v,hv,hv₀,hv₁⟩ := amplitudes (by decide : Odd 15) (by decide : Odd 5)
    t.ne (by omega) hb hc hbc (by omega) (by omega) (by omega)
  rw [hu₀] at qx ex
  rw [hu₁] at qy ey
  rw [hv₀] at ex
  rw [hv₁] at ey
  exact separate h.jn hu hv hc (sub_ne_zero.mpr hbc) hx hy he qx qy ex ey

theorem seventh (g : Routed P Q H z 2 3 84 21 24 9 3 1 3 2 8
    ⟨84,21,[(⟨84,21,5,1,21⟩,[9, 3])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨_,_,_,h,hi,hp,hq⟩ := common g.toBranch s ho.order_zero
  obtain ⟨b,hb,h₁⟩ := Cluster.realize s.col_ne ho (show 9 ∈ Opposite.masses L by simp [hl])
  obtain ⟨c,hc,h₂⟩ := Cluster.realize s.col_ne ho (show 3 ∈ Opposite.masses L by simp [hl])
  exact exclude h hb hc (by rintro rfl; omega) ho.order_zero
    ((GD.unit_order s.col_ne b).trans h₁) ((GD.unit_order s.col_ne c).trans h₂)
    hi (reverse h hp hq)

end J2.NineSides
