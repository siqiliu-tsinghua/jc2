module

public import J2.NineTwelve.Weight

/-! # The eightfold child determines the first tangent and kills its weighted moment -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

open DoubleRim TwinNine

theorem nine (h : Face 2 3 12 3 24 P Q f J) (hz : f.rootMultiplicity 0 = 9)
    (hi : Index 2 3 12 57 P Q f 52) (hv : Value (center 0 P) (center 0 Q) 18 180 13 w) :
    ∃ u p : K, Sample P Q 0 u p ∧ p ≠ 0 ∧ 8*p^2 ≠ w*(3*J) ∧
      ∀ b t l, Value (center 0 P) (center 0 (curve b u t*Q)) 18 180 14 l → l = 0 := by
  obtain ⟨U,V,H,u,a,path,hg,t,hc,s,ha,hb,hne⟩ := resolve CoupledNines.approach h hz hi
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t le_rfl
  have hs := stage h hz path hg t hc s ha hb hne
  let A := focus 1 1 18 (center 0 P)
  let B := focus 1 1 27 (center 0 Q)
  have ht : Source A B 6 9 2 := ⟨J,by norm_num; exact hs.equation⟩
  have hp : border A = C ((amplitude f 9 0)^2)*((X-C u)^16*(X-C a)^2) := by
    rw [hs.first,stem,pair,mul_pow,map_pow,mul_pow,← pow_mul]
  have hj : localJac 6 9 (center u A) (center u B) = MvPolynomial.C J*x K^13 := by
    rw [center,localJac_subst_y,hs.equation]
    simp [y]
  have he : stem (amplitude f 9 0) u a = (X-C u)^8*(C (amplitude f 9 0)*(X-C a)) := by
    unfold stem pair; ring
  obtain ⟨U,V,path',hh,t'⟩ := hs.chart.forced (a := 1) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path' t' (by decide)
  have form := t'.endForm (d := 1) hh path' hs.first hs.second hj he
    (by decide) (by decide) (by decide)
  norm_num at form
  have h₀ := hv.next (by decide) t.ap t.bp t.first t.second
    (j := 3) (M := 30) (by decide) (by decide)
  have ho := AtIndex.only (k := 16) (l := 2) h₀ (by decide) (by decide) (by decide)
    (pow_ne_zero 2 hs.hu) hne hp ht.single (by decide) (by decide)
  obtain ⟨T,hT,hc',hd⟩ := ho.leading (by decide) t'.ap t'.bp t'.first t'.second
    (by decide) (by decide) form.da
  obtain ⟨hn,hl⟩ := eight_test form (mul_ne_zero hs.hu (sub_ne_zero.mpr hne))
    (mul_ne_zero (by norm_num) h.jn) hT hc' hd
  refine ⟨u,_,DoubleRim.sample (k := 1) (by decide)
    (nine_window (m := 18) (n := 16) u t.first t'.first)
    (nine_window (m := 27) (n := 24) u t.second t'.second),hn,hl,?_⟩
  intro b t₀ l hL
  rw [map_mul] at hL
  have h₁ := weighted hL (by decide) t.ap t.bp t.first t.second (small_factor _ _ _)
    (j := 3) (M := 30) (by decide) (by decide)
  have hw := AtIndex.only (k := 16) (l := 2) h₁ (by decide) (by decide) (by decide)
    (pow_ne_zero 2 hs.hu) hne hp (ht.multiple _) (by decide) (by decide)
  rw [map_mul] at hw
  by_contra hne'
  have hu := hw.zoom_min hne' (by decide) t'.ap t'.bp t'.first
    (n := 1+1*24) (by
      rw [map_mul,expand_focus t'.second,pow_add]
      exact mul_dvd_mul (small_delay _ _ _) (dvd_mul_right _ _)) (by decide)
  exact absurd hu (by decide)

end J2.NineTwelve
