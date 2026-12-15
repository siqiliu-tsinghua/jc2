module

public import J2.DoubleSeven.Vanishing

/-! # Weighted moment tests in the remaining three-group configuration -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
variable {r : ℕ} {G : Plane K}

omit [CharZero K] [IsAlgClosed K] in
private theorem remove (hf : f ≠ 0) (z : K) :
    ∃ g : K[X], g ≠ 0 ∧ g.natDegree + f.rootMultiplicity z = f.natDegree ∧
      g.rootMultiplicity z = 0 ∧ ∀ u, u ≠ z → g.rootMultiplicity u = f.rootMultiplicity u := by
  obtain ⟨g,hg,hn⟩ := order_factor hf z
  have h₁ : g ≠ 0 := fun hh => hn (by rw [hh,eval_zero])
  have h₂ := pow_ne_zero (f.rootMultiplicity z) (X_sub_C_ne_zero z)
  refine ⟨g,h₁,?_,rootMultiplicity_eq_zero hn,fun u hu => ?_⟩
  · conv_rhs => rw [hg]
    rw [natDegree_mul h₂ h₁,natDegree_pow,natDegree_X_sub_C,mul_one,add_comm]
  · symm
    rw [hg,rootMultiplicity_mul (mul_ne_zero h₂ h₁),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hu]),zero_add]

theorem Outer.third (h : Outer P Q R f J) (ha : a ≠ 0)
    (h₀ : (rim P).rootMultiplicity 0 = 16) (h₁ : (rim P).rootMultiplicity a = 16) :
    ∃ b : K, b ≠ 0 ∧ b ≠ a ∧ (rim P).rootMultiplicity b = 8 ∧
      ∀ z, 0 < (rim P).rootMultiplicity z → z = 0 ∨ z = a ∨ z = b := by
  obtain ⟨g,hg,hd,hu,he⟩ := remove (show rim P ≠ 0 from h.top.faceCol_ne (by decide)) 0
  obtain ⟨p,hp,hd',hv,hf⟩ := remove hg a
  rw [he _ ha,h₁] at hd'
  rw [h₀,h.degree_rim] at hd
  have hp' : p.natDegree = 8 := by omega
  have h₀' : p.rootMultiplicity 0 = 0 := (hf _ ha.symm).trans hu
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root p (by simp [degree_eq_natDegree hp,hp'])
  have hb' := (rootMultiplicity_pos hp).mpr hb
  have hb₀ : b ≠ 0 := by rintro rfl; omega
  have hb₁ : b ≠ a := by rintro rfl; omega
  have he' := (hf _ hb₁).trans (he _ hb₀)
  have hb8 : p.rootMultiplicity b = 8 := by
    have := order_le_degree p b
    have := h.orders b
    omega
  refine ⟨b,hb₀,hb₁,he'.symm.trans hb8,fun z hz => ?_⟩
  by_contra! hn
  have ho := (hf z hn.2.1).trans (he z hn.1)
  have := Cover.two_orders hp hn.2.2
  omega

structure Three (P Q R : Plane K) (f : K[X]) (J a b c u w : K) : Prop extends
    Outer P Q R f J where
  na : a ≠ 0
  nb : b ≠ 0
  sep : b ≠ a
  orders₀ : (rim P).rootMultiplicity 0 = 16
  orders₁ : (rim P).rootMultiplicity a = 16
  orders₂ : (rim P).rootMultiplicity b = 8
  cover : ∀ z, 0 < (rim P).rootMultiplicity z → z = 0 ∨ z = a ∨ z = b
  one : DiagonalGroup (J2.tilt a P) 16 24 0 (X-C c)
  two : DiagonalGroup P 16 24 0 (X-C u)
  light : DiagonalGroup (J2.tilt b P) 8 32 2 (X-C w)

theorem Outer.three (h : Outer P Q R f J) (ha : a ≠ 0)
    (h₀ : (rim P).rootMultiplicity 0 = 16) (h₁ : (rim P).rootMultiplicity a = 16) :
    ∃ b c u w : K, Three P Q R f J a b c u w := by
  obtain ⟨b,hb,hs,h₂,hc⟩ := h.third ha h₀ h₁
  obtain ⟨c,s⟩ := (h.shift a).line ((h.rim_shift a).trans h₁) (t := 0) (l := 24) (by decide) rfl
  obtain ⟨u,t⟩ := h.line h₀ (t := 0) (l := 24) (by decide) rfl
  obtain ⟨w,v⟩ := (h.shift b).line ((h.rim_shift b).trans h₂) (t := 2) (l := 32) (by decide) rfl
  exact ⟨b,c,u,w,h,ha,hb,hs,h₀,h₁,h₂,hc,s,t,v⟩

theorem Three.zero (h : Three P Q R f J a b c u w) (hr : r ≤ 3)
    (h₁ : Test a (X-C c) G j r) (h₂ : Test 0 (X-C u) G j r)
    (h₃ : Test b (X-C w) G j ((r:ℤ)+2)) : Vanishes P Q G r := by
  apply h.vanishes h₁.bound hr
  intro z k hk ho
  subst k
  rcases h.cover z hk with rfl | rfl | rfl
  · rw [h.orders₀,J2.tilt_zero]
    exact ⟨_,_,_,h.two,by simpa⟩
  · rw [h.orders₁]
    exact ⟨_,_,_,h.one,by simpa⟩
  · rw [h.orders₂]
    exact ⟨_,_,_,h.light,by simpa⟩

theorem Three.tests (h : Three P Q R f J a b c u w) (hr : r ≤ 3)
    (h₁ : n+l ≤ r+m) (h₂ : m+l ≤ r+n) (h₃ : m+n ≤ r+l+2) :
    Vanishes P Q (probe a (X-C c)^m*probe 0 (X-C u)^n*probe b (X-C w)^l) r := by
  have t := meet a (natDegree_X_sub_C c)
  have s := meet 0 (natDegree_X_sub_C u)
  have v := meet b (natDegree_X_sub_C w)
  apply h.zero (j := m*1+n*1+l*1) hr
  · exact (((t.pow m).mul ((free s.bound).pow n)).mul ((free v.bound).pow l)).mono (by omega)
  · exact ((((free t.bound).pow m).mul (s.pow n)).mul ((free v.bound).pow l)).mono (by omega)
  · exact ((((free t.bound).pow m).mul ((free s.bound).pow n)).mul (v.pow l)).mono (by omega)

theorem Twin.groups (h : Twin P Q R f J) :
    (∃ U V W a c p, Pair U V W f J a c p) ∨ (∃ U V W a b c u w, Three U V W f J a b c u w) := by
  obtain ⟨U,V,W,g,h₀,a,ha,h₁|h₁⟩ := h.outer
  · exact .inr ⟨_,_,_,_,g.three ha h₀ h₁⟩
  · exact .inl ⟨_,_,_,g.pair h₀ h₁⟩

end J2.DoubleSeven
