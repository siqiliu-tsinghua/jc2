module

public import J2.Poles.ThreeHalves

/-! # The outer interval between 3/2 and 3 at triple height -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {A : ℤ}
    {m n E F : ℕ} {J : K}

theorem after_three_halves (hy : 0 < w 1) (hl : 3*w 1 < 2*w 0) (hu : w 0 < 2*w 1) :
    Gaps 4 (faceCol w A P) := by
  intro i j hi hj hij
  have h₀ := between (p := 1) hy (by omega) (by omega) le_rfl hi hj hij
  by_contra! he
  obtain ⟨d,hd,he'⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he'] at h₁
  rw [wt_pair,ht',show j = i+3 by omega,Nat.cast_add,Nat.cast_ofNat] at h₂
  have hx : 0 < w 0 := by omega
  have hw : w 0 < 3*w 1 := by omega
  have ha : (t 0:ℤ)+1 < d 0 := lt_of_mul_lt_mul_right (by
    linear_combination h₁.symm + h₂ + hw) hx.le
  have hb : (d 0:ℤ) < t 0+2 := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + hl) hx.le
  omega

namespace OuterOrders
variable [CharZero K] [IsAlgClosed K] (h : OuterOrders P m E) (hm : m = 3*E)
include h hm

theorem triple_mono (hp : Level (dir 3 2) P m)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    {c : ℕ} (h₀ : 0 < c) (hc : n+c = E+F) : MonoRow (dir 3 2) P m := by
  have he := h.ep
  have hL : dir 3 2 0*(E:ℤ) < m*dir 3 2 1 := by simp; omega
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne (by decide)
  have hd := hp.faceCol_degree h.vertex (by decide) (by decide)
  have hg := nonintegral_gap (P := P) (w := dir 3 2) (A := m*dir 3 2 1) (by decide)
  have hx (z : K) (hz : (faceCol (dir 3 2) (m*dir 3 2 1) P).rootMultiplicity z = m) :
      MonoRow (dir 3 2) P m := by
    by_cases ht : z = 0
    · subst z
      exact zero_mono hp h.vertex (by decide) (by decide) hz
    have := hg.order_bound ht
    omega
  by_cases hh : ∃ z, PureRow (dir 3 2) P m z
  · obtain ⟨z,c,hn,he⟩ := hh
    apply hx z
    rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn)
      (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_C,zero_add,
      rootMultiplicity_X_sub_C_pow]
  obtain ⟨_,z,hz,hdiv⟩ := outer_pole hj hn hc h.vertex (by omega)
    (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left m h₀))
    (by decide) (by decide) hL hp hh
  have hle := (order_le_degree _ z).trans_eq hd
  apply hx z
  obtain ⟨u,hu⟩ := h.orders (by decide) (by decide) hL ht z
  have h₃ : (3:ℤ)*E ∣ (3*(c:ℤ)-2)*u*E := by
    rw [hu,hm,dir_one,dir_zero] at hdiv
    push_cast at hdiv
    convert hdiv using 1 <;> ring
  have hdv := (mul_dvd_mul_iff_right (Int.natCast_pos.mpr he).ne').mp h₃
  have h₂ : (3:ℤ) ∣ 2*u := by
    obtain ⟨a,ha⟩ := hdv
    exact ⟨(c:ℤ)*u-a,by linear_combination -ha⟩
  have hh' : u ≤ 3 := by rw [hu,hm,mul_comm 3] at hle; exact Nat.le_of_mul_le_mul_left hle he
  have hp' := Nat.pos_of_mul_pos_left (hu ▸ hz : 0 < E*u)
  rw [hu,show u = 3 by omega,mul_comm,hm]

theorem jump_triple {v w : Weight} (hp : Level v P m) (hf : MonoRow v P m)
    (hs : ∀ u t : ℤ, 0 < u → 0 < t → let y := blend v w u t
      0 < y 0 ∧ 0 < y 1 ∧ y 0 < 3*y 1 ∧ Gaps 4 (faceCol y (m*y 1) P)) :
    Level w P m := by
  have he := h.ep
  have hh := (hf.top w).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let y := blend v w u t
  obtain ⟨hx,hy,hl,hgap⟩ := hs u t hu ht
  change Gaps 4 (faceCol y (m*y 1) P) at hgap
  rw [show u*(↑m*v 1)+t*(↑m*w 1) = ↑m*y 1 by simp [y,blend]; ring] at hb hd
  change Level y P m at hb
  have ht' := top_of_mem hb h.vertex (by simp [wt_idx])
  have hn' := ht'.faceCol_ne hx.ne'
  have hdeg := hb.faceCol_degree h.vertex hx hy
  have hz : (faceCol y (m*y 1) P).rootMultiplicity 0 = m := by
    apply le_antisymm ((order_le_degree _ _).trans_eq hdeg)
    by_contra! hz
    obtain ⟨a,_,ha,ha'⟩ := hgap.order_at_zero hn' (hz.trans_eq hdeg.symm)
    have hh' : y 0*E < m*y 1 := by
      rw [hm,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination (E:ℤ)*hl
    have := Nat.le_of_dvd ha (h.orders hy hx.ne' hh' ht' a)
    omega
  have hmono := zero_mono hb h.vertex hx hy hz
  rw [hmono.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

theorem half_of_triple (hp : Level (dir 3 2) P m)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    {c : ℕ} (h₀ : 0 < c) (hc : n+c = E+F) : Level (dir 2 1) P m := by
  apply h.jump_triple hm hp (h.triple_mono hm hp hj hn h₀ hc)
  intro u t hu ht
  let y := blend (dir 3 2) (dir 2 1) u t
  have hx : y 0 = u*3+t*2 := by simp [y,blend]
  have hy : y 1 = u*2+t := by simp [y,blend]
  change 0 < y 0 ∧ 0 < y 1 ∧ y 0 < 3*y 1 ∧ Gaps 4 (faceCol y (m*y 1) P)
  exact ⟨by omega,by omega,by omega,after_three_halves (by omega) (by omega) (by omega)⟩

theorem third_of_half (hp : Level (dir 2 1) P m)
    (hf : MonoRow (dir 2 1) P m) : Level (dir 3 1) P m := by
  apply h.jump_triple hm hp hf
  intro u t hu ht
  let y := blend (dir 2 1) (dir 3 1) u t
  have hx : y 0 = u*2+t*3 := by simp [y,blend]
  have hy : y 1 = u+t := by simp [y,blend]
  change 0 < y 0 ∧ 0 < y 1 ∧ y 0 < 3*y 1 ∧ Gaps 4 (faceCol y (m*y 1) P)
  exact ⟨by omega,by omega,by omega,between (p := 2) (by omega) (by omega) (by omega) (by decide)⟩

end OuterOrders

end J2.Poles
