module

public import J2.Hankel.Triple

/-! # Splitting the two by two determinant at coprime factors -/

@[expose] public section
noncomputable section
namespace J2.Hankel
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T U V Z : Plane K}
    {i j k m n N E F a b l : ℕ} {c : ℤ} {z : K}
    {f g h p q r u v w : K[X]}

theorem det_congr (hp : X^N ∣ f-p) (hq : X^N ∣ g-q) (hr : X^N ∣ h-r) (hi : i < N) :
    (det f g h).coeff i = (det p q r).coeff i := by
  have he : X^N ∣ det f g h-det p q r := by
    rw [show det f g h-det p q r = (f-p)*h + p*(h-r)-(g-q)*(g+q) by unfold det; ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hr _))
      (dvd_mul_of_dvd_left hq _)
  simpa only [coeff_sub,sub_eq_zero] using X_pow_dvd_iff.mp he _ hi

theorem Read.split (t : Read P Q B (k+l) N f) (hk : 0 < k) (hl : 0 < l)
    (hp : p.Monic) (hpd : p.natDegree = k) (hq : q.Monic) (hqd : q.natDegree = l)
    (he : border B = p*q) (hc : IsCoprime p q) (hn : 0 < N) :
    ∃ D U u v, Read P Q D k N u ∧ Read P Q U l N v ∧ border D = p ∧ border U = q ∧
      X^N ∣ f-(u+v) := by
  obtain ⟨R,t,rfl⟩ := t
  obtain ⟨D,U,S,T,s,w,hd,hu,_⟩ := t.split hk hl hp hpd hq hqd he hc hn
  refine ⟨D,U,_,_,⟨_,s,rfl⟩,⟨_,w,rfl⟩,hd,hu,X_pow_dvd_iff.mpr ?_⟩
  intro j hj
  obtain ⟨_,_,_,_,s',w',hd',hu',e⟩ := t.split hk hl hp hpd hq hqd he hc hj
  have hs := x_dvd_entry (s.unique s' (hd.trans hd'.symm)) hj (k-1)
  have hw := x_dvd_entry (w.unique w' (hu.trans hu'.symm)) hj (l-1)
  rw [entry_sub,sub_eq_zero] at hs hw
  rw [coeff_sub,coeff_add,slice_coeff,slice_coeff,slice_coeff,e,hs,hw,sub_self]

theorem Triple.split (t : Triple P Q B (k+l) N f g h) (hk : 0 < k) (hl : 0 < l)
    (hp : p.Monic) (hpd : p.natDegree = k) (hq : q.Monic) (hqd : q.natDegree = l)
    (he : border B = p*q) (hc : IsCoprime p q) (hi : i < N) :
    ∃ D U f₁ f₂ g₁ g₂ h₁ h₂, Triple P Q D k N f₁ g₁ h₁ ∧ Triple P Q U l N f₂ g₂ h₂ ∧
      (det f g h).coeff i =
        (det f₁ g₁ h₁).coeff i + (det f₂ g₂ h₂).coeff i +
        (f₁*h₂).coeff i + (h₁*f₂).coeff i - (g₁*g₂).coeff i - (g₁*g₂).coeff i := by
  have hn : 0 < N := by omega
  obtain ⟨D,U,f₁,f₂,d,u,hd,hu,hf⟩ := t.zero.split hk hl hp hpd hq hqd he hc hn
  obtain ⟨_,_,g₁,g₂,e,v,he',hv,hg⟩ := t.one.split hk hl hp hpd hq hqd he hc hn
  obtain ⟨_,_,h₁,h₂,a,b,ha,hb,hh⟩ := t.two.split hk hl hp hpd hq hqd he hc hn
  refine ⟨D,U,f₁,f₂,g₁,g₂,h₁,h₂,⟨d,e.swap d (he'.trans hd.symm),a.swap d (ha.trans hd.symm)⟩,
    ⟨u,v.swap u (hv.trans hu.symm),b.swap u (hb.trans hu.symm)⟩,?_⟩
  rw [det_congr hf hg hh hi,show det (f₁+f₂) (g₁+g₂) (h₁+h₂) =
      det f₁ g₁ h₁ + det f₂ g₂ h₂ + f₁*h₂ + h₁*f₂ - g₁*g₂ - g₁*g₂ by unfold det; ring]
  simp only [coeff_add,coeff_sub]

theorem factor_or_pure [IsAlgClosed K] (hm : 0 < m) (hb : MonicY B m) :
    (∃ z : K, border B = (X-C z)^m) ∨
    ∃ k l : ℕ, ∃ p q : K[X], m = k+l ∧ 0 < k ∧ 0 < l ∧ p.Monic ∧ p.natDegree = k ∧
      q.Monic ∧ q.natDegree = l ∧ border B = p*q ∧ IsCoprime p q := by
  have h₀ := hb.border_ne
  have ht := hb.border_degree
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (border B) (by
    rw [degree_eq_natDegree h₀,ht]; simp [hm.ne'])
  obtain ⟨g,hg,hn⟩ := order_factor h₀ z
  have hgn : g ≠ 0 := fun he => hn (by rw [he,eval_zero])
  have hd := congrArg natDegree hg
  rw [ht,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hgn,natDegree_pow,
    natDegree_X_sub_C,mul_one] at hd
  have hk := (rootMultiplicity_pos h₀).mpr hz
  have hpow := (monic_X_sub_C z).pow ((border B).rootMultiplicity z)
  have hgm := hpow.of_mul_monic_left (hg ▸ hb.border_monic)
  by_cases hgl : g.natDegree = 0
  · rw [hgm.natDegree_eq_zero.mp hgl,mul_one] at hg
    exact .inl ⟨z,by rw [show m = (border B).rootMultiplicity z by omega]; exact hg⟩
  exact .inr ⟨_,_,_,_,hd,hk,Nat.pos_of_ne_zero hgl,hpow,by simp,hgm,rfl,hg,
    (coprime_linear hn).pow_left⟩

end J2.Hankel
