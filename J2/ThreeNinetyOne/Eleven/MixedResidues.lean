module

public import J2.ThreeNinetyOne.Eleven.MixedPrefix

/-! # Two independent residue equations from the mixed terminal form -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven.Mixed
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

variable [CharP K 7]

theorem first_pole (ha : a ≠ 0) (hn : a ≠ b) :
    ∃ n, PoleAt (form a b c) a n ∧ (n:K) ≠ 0 ∧ (n:K) ≠ 1 := by
  by_cases hc : a = c
  · subst c
    exact ⟨41,PoleAt.pair (m:=13) ha hn (by unfold form; ring),
      char_ne 41 (by decide),char_ne_one 41 (by decide) (by decide)⟩
  exact ⟨40,PoleAt.triple (m:=13) (k:=1) ha hn hc (by unfold form; ring),
    char_ne 40 (by decide),char_ne_one 40 (by decide) (by decide)⟩

theorem two_positions (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) (hc : b ≠ c)
    (x : Direction (form a b c) u v z) :
    ∃ (r s : K[X]) (J : K), Response 7 37 38 (form a b c) r s
      (secondDrive (form a b c) 0 0 z) J ∧ 2*J*z ≠ 0 := by
  obtain ⟨r,s,J,hr,he⟩ := x.second
  obtain ⟨n,hp,h₁,h₂⟩ := first_pole (c:=c) ha hn
  have hp' : PoleAt (form a b c) b 13 :=
    PoleAt.triple (m:=40) (k:=1) hb hn.symm hc (by unfold form; ring)
  obtain ⟨t,ht,dt⟩ := prefix_six (form a b c)
  have hd := first_value ha hn (truncation hb ht dt)
  have hn' : (b-a)^4*(b-c) ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hn.symm))
    (sub_ne_zero.mpr hc)
  have hj := hp.source h₁ hr he x.unit ht dt (fun h => hn' (by rw [← hd,h,mul_zero]))
  have h₃ := hp.moves ha h₁ h₂ hr hj x.unit
  have h₄ := hp'.moves hb (char_ne 13 (by decide)) (char_ne_one 13 (by decide) (by decide))
    hr hj x.unit
  have hu : u = 0 := (mul_eq_zero.mp (show (a-b)*u = 0 by
    rw [sub_mul,← h₃,← h₄,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  subst u
  rw [mul_zero] at h₃
  subst v
  have hz : z ≠ 0 := by simpa using x.active
  exact ⟨r,s,J,hr,mul_ne_zero (mul_ne_zero (char_ne 2 (by decide)) hj) hz⟩

theorem third_position (ha : a ≠ 0) (hb : b ≠ 0)
    (h₀ : (form a b c).coeff 0 = 1)
    (hr : Response 7 37 38 (form a b c) r s (secondDrive (form a b c) 0 0 z) J)
    (hz : 2*J*z ≠ 0) : c ≠ 0 := by
  rintro rfl
  have hx : form a b 0 = L a^40*L b^13 := by simp [form,linear]
  rw [hx] at hr h₀
  have hp := (LogRow.power (L a) 40).mul (LogRow.power (L b) 13)
  have da : (L a).natDegree ≤ 1 := by unfold linear; compute_degree
  have db : (L b).natDegree ≤ 1 := by unfold linear; compute_degree
  have dd := (GD.radial_le _).trans da
  have de := (GD.radial_le _).trans db
  have ht := hr.top_drop hp h₀ (d:=2) (by decide) (by compute_degree; omega)
    (by compute_degree; omega) (mul_ne_zero (linear_ne _) (linear_ne _)) hz
  have hh :
      ((40:ℕ):K[X])*GD.radial (L a)*L b+L a*(((13:ℕ):K[X])*GD.radial (L b))-5*(L a*L b) =
      C (48*a*b)*X^2+C (35*a+8*b)*X-5 := by
    norm_num [GD.radial,linear]
    simp only [map_ofNat]
    ring
  rw [hh,coeff_sub,coeff_add,coeff_C_mul_X_pow,coeff_mul_X,coeff_C] at ht
  have he : 48*a*b = 0 := by simpa using ht
  exact mul_ne_zero (mul_ne_zero (char_ne 48 (by decide)) ha) hb he

theorem residues (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) (hc : b ≠ c)
    (x : Direction (form a b c) u v z) :
    c ≠ 0 ∧ b^4*(2*c-a-b)^7 = a^4*(b-c)^7 ∧ c^4*(b-a)^7 = a^4*(b-c)^7 := by
  obtain ⟨r,s,J,hr,hz⟩ := two_positions ha hb hn hc x
  have hn' := third_position ha hb x.unit hr hz
  obtain ⟨t,ht,dt⟩ := prefix_six (form a b c)
  have hd := truncation hb ht dt
  obtain ⟨n,hp,h₁,_⟩ := first_pole (c:=c) ha hn
  have hp' : PoleAt (form a b c) b 13 :=
    PoleAt.triple (m:=40) (k:=1) hb hn.symm hc (by unfold form; ring)
  have he := hp.prefix_value ha h₁ hr x.unit ht dt
  have he' := hp'.prefix_value hb (char_ne 13 (by decide)) hr x.unit ht dt
  rw [first_value ha hn hd] at he
  rw [middle_value hb hd] at he'
  have hr₀ : r.coeff 0 ≠ 0 := by
    intro hx
    rw [hx,zero_mul,zero_mul] at he
    exact (neg_ne_zero.mpr hz) he.symm
  have hw := mul_ne_zero hr₀ (pow_ne_zero 28 (sub_ne_zero.mpr hn.symm))
  refine ⟨hn',mul_left_cancel₀ hw ?_,?_⟩
  · linear_combination he'-he
  by_cases eq : c = a
  · rw [eq]
  have hq : PoleAt (form a b c) c 1 :=
    PoleAt.triple (m:=40) (k:=13) hn' eq hc.symm (by unfold form; ring)
  have hg := hq.prefix_value hn' (char_ne 1 (by decide)) hr x.unit ht dt
  rw [last_value hn' hc.symm hd] at hg
  apply mul_left_cancel₀ hw
  linear_combination hg-he

end J2.ThreeNinetyOne.Eleven.Mixed
