module

public import J2.FourHundred.FifteenTwoSplit
public import J2.FourHundred.FifteenTwoPoint

/-! # The two moments before local shifts -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}
theorem early (h : Chart P Q 2 5 5 7 3) (hi : i < 6)
    (hv : Value (P^2) (G*Q) 12 128 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := tip h
  obtain ⟨α,T,hg⟩ := path.carry_powers
  have u := hg 2 1 (G:=G) (m:=12) (N:=128) (i:=i) (v:=v)
    (by decide) (by rwa [pow_one])
  rw [pow_one] at u
  exact lower (by decide) t.ap t.bp (t.first.inward_power 2) t.second
    (p:=0) (G:=_) (by simpa only [pow_zero,one_mul] using u) (by omega) (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem Point.child (h : Point P Q U V u κ J) (hv : Value (U^2) (y K^p*V) 12 128 i v)
    (hj : j+(7*p+7*15) = 5*i+7*11) (hp : p ≤ 1) :
    AtIndex (focusP U ^2) (y K^p*focusQ V) 12 8 j v := by
  have h' : Value (U^2) (y K^p*V^1) (2*(2*3)) 128 i v := by rwa [pow_one V]
  have t := h.tie
  have r := h'.weighted_child (j:=j) (M:=8) (by decide) t.ap t.bp
    (t.first.inward_power 2) t.second (by omega) (by omega)
  rw [t.first.focus_power,pow_one] at r
  exact r

theorem Point.measure (h : Point P Q U V u κ J) (g : Chart P Q 2 5 5 7 3)
    (hc : Value (P^2) Q 12 128 7 w) (hv : Value (P^2) (y K*Q) 12 128 7 v) :
    25*u^3*v^4 = -5*J/4 ∧ 11*w = -5*κ*v := by
  obtain ⟨m,hm,h2,h7,h1⟩ := h.signal.reads
  have values : ∀ j p : ℕ, p ≤ 1 → ∃ t, Value (P^2) (y K^p*Q) 12 128 j t := by
    intro j p hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl|rfl
    · rw [pow_zero,one_mul]
      obtain ⟨B,R,h',hb,_⟩ := hc
      exact ⟨_,B,R,h',hb,rfl⟩
    · rw [pow_one]
      obtain ⟨B,R,h',hb,_⟩ := hv
      exact ⟨_,B,R,h',hb,rfl⟩
  have h₀ : Before (P^2) Q 12 128 6 1 := by
    intro j hj p hp
    obtain ⟨t,ht⟩ := values j p hp
    rwa [early g hj ht] at ht
  have h₁ : Before (P^2) Q 12 128 7 1 := by
    intro j hj p hp
    by_cases he : j < 6
    · exact h₀ j he p hp
    obtain ⟨t,ht⟩ := values j p hp
    have ht' := h₀.along (by decide) (by decide) (by decide) h.path hp (by omega) ht
    suffices t = 0 by rwa [this] at ht
    rcases (by omega : p = 0 ∨ p = 1) with rfl|rfl
    · apply h2
      simpa only [pow_zero,one_mul] using h.child (j:=2) ht' (by omega) (by decide)
    · have r := h.tie
      exact lower (by decide) r.ap r.bp (r.first.inward_power 2) r.second
        (p:=1) (G:=1) (by rwa [mul_one]) (by omega) (by decide)
  have f := h₁.along (by decide) (by decide) (by decide) h.path (j:=7) (v:=v)
    (p:=1) (by decide) le_rfl (by rwa [pow_one])
  have e := h₁.along (by decide) (by decide) (by decide) h.path (j:=7) (v:=w)
    (p:=0) (by decide) le_rfl (by rwa [pow_zero,one_mul])
  rw [h1 v (by simpa only [pow_one] using h.child (j:=0) f (by decide) (by decide))]
  exact ⟨hm,h7 _ (by simpa only [pow_zero,one_mul] using h.child (j:=7) e (by decide) (by decide))⟩

theorem Point.read (h : Point P Q U V u κ J) (g : Chart P Q 2 5 5 7 3)
    (hc : Value (P^2) Q 12 128 7 w)
    (hv : Value (P^2) ((y K+MvPolynomial.C z)*Q) 12 128 7 v) :
    ∃ m : K, 25*u^3*m^4 = -5*J/4 ∧ 11*v = (11-5*(z*κ))*m := by
  have f : Value (P^2) (y K*Q) 12 128 7 (v + -z*w) := by
    convert hv.add (hc.pad (-z) 0) using 1
    rw [pow_zero,one_mul,map_neg]
    ring
  obtain ⟨hm,he⟩ := h.measure g hc f
  refine ⟨_,hm,?_⟩
  linear_combination z * he

end J2.FourHundred.FifteenTwo
