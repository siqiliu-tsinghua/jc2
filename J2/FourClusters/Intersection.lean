module

public import J2.FourClusters.Nonzero

/-! # The only possible intersection has pure fourth order -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

variable {p q k o : K}

variable [CharZero K]

theorem LowerRows.flat (h : LowerRows p q 0 0 z v w) (hz : Ratio z) :
    p = 0 ∧ q = 0 ∧ v = 0 := by
  have hw := (mul_eq_zero.mp h.constant).resolve_left hz.ne
  have hv := h.fifth
  rw [hw] at h
  have he : -24*p^4+20*p^2*q-q^2 = 0 := by
    linear_combination h.fourth-8*p*hv
  have ht : 4*p*q*(10*p^2+q) = 0 := by
    linear_combination h.third-(10*p^2+q)*hv
  have hp : p = 0 := by
    by_contra hn
    have hm := (mul_eq_zero.mp ((mul_eq_zero_iff_left
      (mul_ne_zero (by norm_num : (4:K) ≠ 0) hn)).mp (show 4*p*(q*(10*p^2+q)) = 0 by
        rw [← mul_assoc,ht])))
    apply pow_ne_zero 4 hn
    rcases hm with he'|he'
    · linear_combination (-he+(20*p^2-q)*he')/24
    linear_combination (-he+(30*p^2-q)*he')/324
  subst p
  have hq : q = 0 := by
    by_contra hn
    exact pow_ne_zero 2 hn (by simpa using he)
  exact ⟨rfl,hq,by simpa using hv⟩

omit [CharZero K] in
theorem Aligned.meet (h : Aligned G A B l J) (hg : G.g₀ = 0) : G.g₁ = 0 := by
  let t := -G.g₁/l
  have ht : l*t = -G.g₁ := mul_div_cancel₀ _ h.pair.ln
  have he := h.along (z := 0) (t := t) (by simp [Quart.poly,hg])
  have hd : (derivative G.poly).eval 0 + l*t = 0 := by
    rw [ht]
    simp [Quart.poly,derivative_pow]
  rw [hd,mul_zero,zero_mul,zero_mul,sub_zero,mul_zero] at he
  have hv : t = 0 := by
    by_contra hn
    exact mul_ne_zero h.pair.jn (pow_ne_zero 2 hn) he.symm
  rw [hv,mul_zero] at ht
  exact neg_eq_zero.mp ht.symm

structure Flat (G : Quart K) (A B : Cubic K) : Prop where
  g₀ : G.g₀ = 0
  g₁ : G.g₁ = 0
  g₂ : G.g₂ = 0
  g₃ : G.g₃ = 0
  ab : A.b = 0
  ac : A.c = 0
  ad : A.d = 0
  bb : B.b = 0
  bc : B.c = 0

theorem Aligned.flat (h : Aligned G A B l J) : Flat G A B := by
  obtain ⟨z,r,s,v,w,he,ha,hb,hc,hd,hf,H⟩ := h.balance
  have hz := h.pair.ratio he
  obtain ⟨p,q,h₃,h₂,hr,hs,hL⟩ := H.lower
  have h₀ := not_ne_iff.mp (hL.nonzero hz)
  have h₁ := h.meet h₀
  rw [h₀,h₁] at hL
  obtain ⟨rfl,rfl,rfl⟩ := hL.flat hz
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h₃ h₂ hr hs
  have ht {a b c : K} (h' : a*0-l*b = c*0) : b = 0 :=
    (mul_eq_zero.mp (by simpa using h' : l*b = 0)).resolve_left h.pair.ln
  rw [h₃,hr,mul_zero (3:K)] at ha
  rw [h₂,hs,mul_zero (3:K)] at hb
  rw [h₁] at hc
  rw [h₃,hr] at hd
  rw [h₂,hs] at hf
  exact ⟨h₀,h₁,h₂,h₃,ht ha,ht hb,ht hc,ht hd,ht hf⟩

end J2.FourClusters
